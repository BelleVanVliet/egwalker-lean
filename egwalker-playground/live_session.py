"""Persistent bridge to the incremental Lean session (lean-engine/LiveSession.lean).

The Lean process keeps the verified memoized replay state of recently used
document versions. A version is created by extending a parent version with new
events; only those events are replayed. If a parent's state is not loaded (LRU
eviction or a restarted process), it is rebuilt from its own parent chain, all
in Lean. Unverified: this file (process management, caching, JSON).
There is no Python merge fallback.
"""
from collections import OrderedDict
import json
import os
from pathlib import Path
import selectors
import subprocess
import threading
import time

HERE = Path(__file__).resolve().parent
DEFAULT_BINARY = HERE / 'lean-engine' / '.lake' / 'build' / 'bin' / 'live-session'


def lean_event(e):
    out = {'r': e['id']['replica'], 's': e['id']['seq'],
           'p': [[p['replica'], p['seq']] for p in e['parents']]}
    if e['type'] == 'insert':
        out['ins'] = e['position']
        out['ch'] = e['value']
    else:
        out['del'] = e['position']
    return out


class SessionError(RuntimeError):
    """The Lean process is missing, crashed or timed out (HTTP 503)."""


class SessionRejected(ValueError):
    """Lean rejected the events (HTTP 400): out-of-range index, missing parent..."""


class LiveSession:
    def __init__(self, binary=None, timeout=None, capacity=None):
        self.binary = Path(binary or os.environ.get('LIVE_SESSION_BINARY') or DEFAULT_BINARY)
        self.timeout = float(timeout or os.environ.get('LEAN_TIMEOUT_SECONDS', '10'))
        self.capacity = int(capacity or os.environ.get('LIVE_SESSION_VERSIONS', '48'))
        self.lock = threading.Lock()
        self.proc = None
        self.buffer = b''
        self.next_id = 0
        self.loaded = OrderedDict()  # version ids whose state is in the Lean process
        self.stats = {'calls': 0, 'events_replayed': 0, 'rebuilds': 0, 'restarts': 0, 'last_ms': None}
        if not self.binary.is_file():
            raise SessionError(f'Lean live session not found at {self.binary}; run lake build live-session in lean-engine')

    def _stop(self):
        if self.proc is not None:
            try:
                self.proc.kill(); self.proc.wait(timeout=2)
            except Exception:
                pass
            for pipe in (self.proc.stdin, self.proc.stdout):
                try:
                    pipe.close()
                except Exception:
                    pass
        self.proc = None
        self.buffer = b''
        self.loaded.clear()

    def _call(self, request):
        if self.proc is None or self.proc.poll() is not None:
            self._stop()
            self.stats['restarts'] += 1
            self.proc = subprocess.Popen([str(self.binary)], stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, bufsize=0)
        self.next_id += 1
        request = dict(request, id=self.next_id)
        try:
            self.proc.stdin.write((json.dumps(request, ensure_ascii=False, separators=(',', ':')) + '\n').encode())
        except OSError as exc:
            self._stop()
            raise SessionError(f'Lean session is not running: {exc}') from exc
        deadline = time.monotonic() + self.timeout
        fd = self.proc.stdout.fileno()
        with selectors.DefaultSelector() as sel:
            sel.register(fd, selectors.EVENT_READ)
            while b'\n' not in self.buffer:
                remaining = deadline - time.monotonic()
                if remaining <= 0 or not sel.select(remaining):
                    self._stop()
                    raise SessionError(f'Lean merge timed out after {self.timeout:g} s; the engine was restarted')
                chunk = os.read(fd, 1 << 20)
                if not chunk:
                    self._stop()
                    raise SessionError('Lean session exited unexpectedly')
                self.buffer += chunk
        raw, self.buffer = self.buffer.split(b'\n', 1)
        answer = json.loads(raw)
        if answer.get('id') != self.next_id:
            self._stop()
            raise SessionError('Lean session answered out of order; restarted')
        return answer

    def _extend(self, parent, version, added, tagged=False):
        started = time.perf_counter()
        answer = self._call({'op': 'extend', 'from': parent, 'to': version, 'tagged': tagged,
                             'events': [lean_event(e) for e in added]})
        self.stats['calls'] += 1
        self.stats['last_ms'] = round((time.perf_counter() - started) * 1000, 2)
        if not answer.get('ok'):
            raise SessionRejected(answer.get('error', 'Lean replay failed'))
        self.stats['events_replayed'] += len(added)
        self.loaded[version] = True
        self.loaded.move_to_end(version)
        return answer

    def _evict(self, keep):
        drop = []
        while len(self.loaded) > self.capacity:
            k = next(iter(self.loaded))
            if k in keep:
                self.loaded.move_to_end(k)
                if all(x in keep for x in self.loaded):
                    break
                continue
            self.loaded.pop(k)
            drop.append(k)
        if drop:
            self._call({'op': 'drop', 'keys': drop})

    def _ensure(self, version, lineage):
        """Load `version`'s state, rebuilding missing ancestors in Lean."""
        if version is None:
            return
        chain = []
        v = version
        while v is not None and v not in self.loaded:
            chain.append(v)
            v = lineage(v)[0]
        if chain:
            self.stats['rebuilds'] += 1
        for v in reversed(chain):
            parent, added = lineage(v)
            self._extend(parent, v, added)
        if version in self.loaded:
            self.loaded.move_to_end(version)

    def extend(self, parent, version, added, lineage, tagged=False, keep=()):
        """State of `version` = state of `parent` + `added` (replayed by Lean)."""
        with self.lock:
            self._ensure(parent, lineage)
            answer = self._extend(parent, version, added, tagged)
            self._evict(set(keep) | {version, parent})
            return answer

    def full(self, events):
        """Reference: the unmodified `replayFastState` on the whole event set (tests)."""
        with self.lock:
            answer = self._call({'op': 'full', 'tagged': True, 'events': [lean_event(e) for e in events]})
            if not answer.get('ok'):
                raise SessionRejected(answer.get('error'))
            return answer

    def forget(self, versions):
        """Discard states of versions that were not committed."""
        with self.lock:
            drop = [v for v in versions if self.loaded.pop(v, None)]
            if drop and self.proc is not None:
                try:
                    self._call({'op': 'drop', 'keys': drop})
                except SessionError:
                    pass

    def close(self):
        with self.lock:
            self._stop()
