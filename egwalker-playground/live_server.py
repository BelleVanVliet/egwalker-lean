"""One shared live text document + a private educational sandbox per browser.
Networking, UI and event translation are not formally verified.
"""
from dataclasses import dataclass
from http.server import ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import secrets
import threading
import time
import replica_presence
from urllib.parse import urlsplit

import server as sandbox
import canvas_live
import diagnostics
from live_engine import merge
import live_session
from live_history import schedule, step_data
from collections import OrderedDict

ROOT = Path(__file__).resolve().parent / 'static'
MAX_TEXT = 500
MAX_EVENTS = int(os.environ.get('LIVE_MAX_EVENTS', '1500'))
# Pin a Lean checkpoint on the head chain every ANCHOR_EVENTS events, so an
# old base (offline replica) is rebuilt from a nearby ancestor, not from 0.
ANCHOR_EVENTS = int(os.environ.get('LIVE_ANCHOR_EVENTS', '150'))
MAX_BODY = 48000
TOKEN = re.compile(r'[a-f0-9]{32}\Z')
LOCK = threading.RLock()
HISTORY_SLOTS = threading.BoundedSemaphore(1)
HISTORY_CACHE = OrderedDict()


def valid_text(value):
    return isinstance(value, str) and len(value) <= MAX_TEXT and not any(0xD800 <= ord(c) <= 0xDFFF or c == '\r' for c in value)


def key(event):
    return (event['id']['replica'], event['id']['seq'])


def event_id(pair):
    return {'replica': pair[0], 'seq': pair[1]}


def frontier(events):
    ids = {key(e) for e in events}
    for e in events:
        ids.difference_update((p['replica'], p['seq']) for p in e['parents'])
    return sorted(ids)


class Version:
    """A document version. Each event is stored once, in the `added` of the
    version that introduced it; `events` (= versions[parent].events + added)
    is rebuilt on demand, so versions do not each keep a copy of the history."""
    __slots__ = ('text', 'parent', 'added', 'frontier', 'count', '_store')

    def __init__(self, events, text, parent=None, added=(), store=None):
        self.text, self.parent, self.added, self._store = text, parent, tuple(added), store
        if parent is None:
            self.added = tuple(events)
            self.frontier = frontier(self.added)
            self.count = len(self.added)
        else:
            # Incremental: no existing event has a new event as a parent, so
            # frontier(E + A) = (frontier(E) | ids(A)) - parents(A). `events`
            # is not needed (callers may pass None).
            base = store[parent]
            ids = set(base.frontier)
            ids.update(key(e) for e in self.added)
            for e in self.added:
                ids.difference_update((p['replica'], p['seq']) for p in e['parents'])
            self.frontier = sorted(ids)
            self.count = base.count + len(self.added)

    @property
    def events(self):
        chunks, v = [], self
        while v.parent is not None:
            chunks.append(v.added)
            v = v._store[v.parent]
        chunks.append(v.added)
        return tuple(e for chunk in reversed(chunks) for e in chunk)


EDIT_WAIT = float(os.environ.get('LIVE_EDIT_WAIT_SECONDS', '20'))


def default_session():
    # The incremental Lean session when it is built; otherwise whole-history
    # replay with the original executable (both are Lean; no Python merge).
    try:
        return live_session.LiveSession()
    except live_session.SessionError:
        return None


class Room:
    def __init__(self, engine=merge, initial='', session=None):
        self.engine = engine
        self.session = session
        # Edits are serialized by edit_lock, so the head cannot change while a
        # Lean merge runs; LOCK is only held for short reads and the commit, so
        # state polls and presence stay responsive during merges.
        self.edit_lock = threading.Lock()
        self.anchors = set()
        self.epoch = secrets.token_hex(16)
        self.versions = {}
        self.versions[0] = Version((), '', store=self.versions)
        self.head = 0
        self.next_version = 1
        self.clients = {}
        self.retries = {}
        if initial:
            if not valid_text(initial):
                raise ValueError('Invalid initial document')
            events = []
            for i, c in enumerate(initial):
                events.append({'id': event_id((0, i)), 'parents': [event_id((0, i - 1))] if i else [], 'type': 'insert', 'position': i, 'value': c})
            self.versions[0] = Version(tuple(events), '', None, tuple(events), self.versions)
            actual = self.replay(None, 0, tuple(events), self.versions[0], 'initial')
            if actual != initial:
                raise RuntimeError('Unexpected initial Lean replay')
            self.versions[0] = Version(tuple(events), actual, None, tuple(events), self.versions)
        elif self.session is not None:
            self.replay(None, 0, (), self.versions[0], 'initial')

    def lineage(self, v):
        version = self.versions[v]
        return version.parent, version.added

    def replay(self, parent, new_id, added, version, phase):
        """Lean document of `version` (= parent's events + `added`)."""
        info = {'count': version.count, 'frontier': version.frontier}
        if self.session is None:
            return diagnostics.replay(self.engine, version.events, phase, **info)
        return diagnostics.replay(
            lambda _: self.session.extend(parent, new_id, added, self.lineage, keep=(self.head, *self.anchors))['text'],
            None, phase, **info)

    def client(self, token):
        if not isinstance(token, str) or not TOKEN.fullmatch(token):
            raise ValueError('Invalid browser identity')
        c = replica_presence.acquire(self.clients, token)
        diagnostics.presence('text', c)
        c['seen'] = time.monotonic()
        return c

    def state(self, token):
        c = self.client(token)
        v = self.versions[self.head]
        active = replica_presence.participants(self.clients)
        return {'epoch': self.epoch, 'version': self.head, 'text': v.text, 'event_count': v.count, 'replica': c['id'], 'participants': active, 'max_text': MAX_TEXT, 'max_events': MAX_EVENTS}

    def history(self):
        return {'epoch': self.epoch, 'version': self.head, 'events': schedule(self.versions[self.head].events)}

    def history_snapshot(self):
        """Caller holds LOCK; the (slow) schedule is computed after releasing it."""
        return self.epoch, self.head, self.versions[self.head].events

    def offline(self, token):
        c = self.client(token)
        c['seen'] = 0
        diagnostics.offline('text', c)
        return {'ok': True}

    def store(self, v):
        n = self.next_version
        self.next_version += 1
        self.versions[n] = v
        return n

    @diagnostics.track_edit('text')
    def edit(self, token, base, operations, request):
        if not self.edit_lock.acquire(timeout=EDIT_WAIT):
            raise RuntimeError('The server is busy merging other edits; your draft is kept and will be retried.')
        try:
            return self._edit(token, base, operations, request)
        finally:
            self.edit_lock.release()

    def _edit(self, token, base, operations, request):
        with LOCK:
            c = self.client(token)
            if not isinstance(request, str) or not TOKEN.fullmatch(request):
                raise ValueError('Invalid request identity')
            if type(base) is not int or base not in self.versions:
                raise ValueError('Unknown document version; keep a copy of your draft and reload.')
            if not isinstance(operations, list) or not 1 <= len(operations) <= MAX_EVENTS:
                raise ValueError('Invalid edit batch')
            retry_key = (token, request)
            signature = json.dumps([base, operations], sort_keys=True)
            if retry_key in self.retries:
                old_signature, branch_id, branch_text = self.retries[retry_key]
                if old_signature != signature:
                    raise ValueError('Request identity was reused for another edit')
                # Idempotent: nothing is applied twice. The response reports the
                # current head, not the head at the time of the first attempt.
                return {**self.state(token), 'branch_version': branch_id, 'branch_text': branch_text, 'retried': True}
            original = self.versions[base]
            head_id = self.head
            head = self.versions[head_id]
        text = original.text
        additions = []
        parents = [event_id(p) for p in original.frontier]
        seq = c['seq']

        def append(kind, pos, char=None):
            nonlocal seq, parents
            eid = event_id((c['id'], seq))
            seq += 1
            ev = {'id': eid, 'parents': parents, 'type': kind, 'position': pos}
            if char is not None:
                ev['value'] = char
            additions.append(ev)
            parents = [eid]
            if head.count + len(additions) > MAX_EVENTS:
                raise ValueError(f'Demo history limit ({MAX_EVENTS} events) reached. Copy your draft before reloading.')

        for op in operations:
            if not isinstance(op, dict):
                raise ValueError('Invalid operation')
            start, count, insert = op.get('start'), op.get('delete'), op.get('insert')
            if type(start) is not int or type(count) is not int or start < 0 or count < 0 or start + count > len(text) or not valid_text(insert):
                raise ValueError('Edit position does not match its original version')
            target = text[:start] + insert + text[start + count:]
            if not valid_text(target):
                raise ValueError(f'Document limit is {MAX_TEXT} characters')
            for _ in range(count):
                append('delete', start)
            for i, char in enumerate(insert):
                append('insert', start + i, char)
            text = target

        # Every accepted branch and union is replayed by Lean (incrementally
        # from the cached state of `base` and of the head). Nothing is
        # committed until both succeed. Never compute a merge in Python.
        if not additions:
            with LOCK:
                result = {**self.state(token), 'branch_version': base, 'branch_text': text}
                self.retries[retry_key] = (signature, base, text)
            return result
        added = tuple(additions)
        branch_id = self.next_version
        merged_id = branch_id if base == head_id else branch_id + 1
        branch = Version(None, text, base, added, self.versions)
        with LOCK:
            self.versions[branch_id] = branch  # provisional: lineage for Lean
        try:
            if self.replay(base, branch_id, added, branch, 'branch') != text:
                raise RuntimeError('Lean local replay disagreed with the edit; nothing committed.')
            if base == head_id:
                merged = branch
            else:
                provisional = Version(None, '', head_id, added, self.versions)
                with LOCK:
                    self.versions[merged_id] = provisional
                result_text = self.replay(head_id, merged_id, added, provisional, 'union')
                if not valid_text(result_text):
                    raise ValueError('Merged document exceeds the demo limit')
                merged = Version(None, result_text, head_id, added, self.versions)
        except BaseException:
            with LOCK:
                self.versions.pop(branch_id, None)
                if merged_id != branch_id:
                    self.versions.pop(merged_id, None)
            if self.session is not None:
                self.session.forget((branch_id, merged_id))
            raise
        with LOCK:
            self.versions[merged_id] = merged
            if merged.count // ANCHOR_EVENTS > head.count // ANCHOR_EVENTS:
                self.anchors.add(merged_id)
            self.next_version = merged_id + 1
            self.head = merged_id
            c['seq'] = seq
            result = {**self.state(token), 'branch_version': branch_id, 'branch_text': text}
            self.retries[retry_key] = (signature, branch_id, text)
            # All successful nonempty edits are bounded by MAX_EVENTS; cap no-ops too.
            if len(self.retries) > 2500:
                self.retries.pop(next(iter(self.retries)))
        return result


ROOM = None


def room():
    global ROOM
    if ROOM is None:
        ROOM = Room(initial=os.environ.get('LIVE_INITIAL_TEXT', 'Welcome to Eg-walker!\n\nThis is a shared document. Try editing it together.'),
                    session=default_session())
    return ROOM


class Handler(sandbox.Handler):
    def setup(self):
        super().setup()
        self.connection.settimeout(20)

    def send_response(self, code, message=None):
        path = getattr(self, 'path', '')
        if code >= 400 and path in ('/live-api/edit', '/live-api/offline', '/canvas-api/edit', '/canvas-api/offline'):
            diagnostics.record('canvas' if path.startswith('/canvas-api/') else 'text', 'http_rejection', endpoint=path, status=code)
        return super().send_response(code, message)

    def serve_file(self, name):
        data = (ROOT / name).read_bytes()
        if name == 'live.html' and self.path == '/download-diagnostic':
            button = b'<a class="button" href="/download-diagnostic.json" title="Download public text and canvas history">Download diagnostics</a>'
            data = data.replace(b'</header>', button + b'</header>', 1)
        mime = {'.html': 'text/html', '.css': 'text/css', '.js': 'application/javascript'}[Path(name).suffix]
        self.send_response(200)
        self.send_header('Content-Type', mime + '; charset=utf-8')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        self.path = urlsplit(self.path).path
        if self.path == '/download-diagnostic.json':
            return diagnostics.download(self, ROOM, LOCK, canvas_live.ROOM, canvas_live.LOCK)
        if self.path in ('/', '/live', '/live.html', '/download-diagnostic'):
            return self.serve_file('live.html')
        if self.path in ('/live.css', '/live.js', '/history.js', '/history.css', '/canvas.js', '/canvas.css'):
            return self.serve_file(self.path[1:])
        if self.path == '/healthz':
            return self.respond(200, {'ok': True})
        if self.path == '/sandbox':
            self.path = '/index.html'
            return super().do_GET()
        if self.path in ('/index.html', '/api/state'):
            return super().do_GET()
        return super().do_GET()

    def history_step(self, data):
        with LOCK:
            r = room()
            version, step = data.get('version'), data.get('step')
            if data.get('epoch') != r.epoch or type(version) is not int or version not in r.versions:
                raise ValueError('History snapshot expired; refresh the history.')
            if type(step) is not int or not 0 <= step <= r.versions[version].count:
                raise ValueError('Invalid replay step')
            cache_key = (r.epoch, version, step)
            if cache_key in HISTORY_CACHE:
                HISTORY_CACHE.move_to_end(cache_key)
                return self.respond(200, HISTORY_CACHE[cache_key])
            events = r.versions[version].events
        # Snapshot is immutable. Expensive replay runs outside the editing lock.
        if not HISTORY_SLOTS.acquire(blocking=False):
            return self.respond(429, {'error': 'Replay busy; try again in a moment.'})
        try:
            result = step_data(schedule(events), step, r.engine)
            with LOCK:
                HISTORY_CACHE[cache_key] = result
                while len(HISTORY_CACHE) > 120:
                    HISTORY_CACHE.popitem(last=False)
            return self.respond(200, result)
        finally:
            HISTORY_SLOTS.release()

    def do_POST(self):
        self.path = urlsplit(self.path).path
        if self.path.startswith('/canvas-api/'):
            return canvas_live.dispatch(self)
        if not self.path.startswith('/live-api/'):
            return super().do_POST()
        try:
            if self.headers.get_content_type() != 'application/json':
                raise ValueError('Expected application/json')
            size = int(self.headers.get('Content-Length', '0'))
            if not 0 < size <= MAX_BODY:
                raise ValueError('Invalid request size')
            data = json.loads(self.rfile.read(size))
            if not isinstance(data, dict):
                raise ValueError('Expected JSON object')
            token = data.get('client')
            if self.path == '/live-api/history-step':
                return self.history_step(data)
            with LOCK:
                if self.path == '/live-api/history':
                    snap = room().history_snapshot()
                    response = None
                elif self.path == '/live-api/state':
                    response = room().state(token)
                elif self.path == '/live-api/edit':
                    if data.get('epoch') != room().epoch:
                        raise ValueError('The server restarted. Your draft is still local; copy it before reloading.')
                    response = None
                elif self.path == '/live-api/offline':
                    response = room().offline(token)
                else:
                    return self.respond(404, {'error': 'Unknown endpoint'})
            if self.path == '/live-api/history':
                epoch, version, events = snap
                response = {'epoch': epoch, 'version': version, 'events': schedule(events)}
            if self.path == '/live-api/edit':
                # Room.edit takes LOCK only briefly; the Lean merge runs outside it.
                response = room().edit(token, data.get('base'), data.get('operations'), data.get('request'))
            return self.respond(200, response)
        except (ValueError, TypeError, KeyError) as exc:
            return self.respond(400, {'error': str(exc)})
        except (RuntimeError, OSError) as exc:
            return self.respond(503, {'error': str(exc)})


if __name__ == '__main__':
    host = os.environ.get('HOST', '127.0.0.1')
    port = int(os.environ.get('PORT', '8001'))
    print(f'Eg-walker Docs: http://{host}:{port}', flush=True)
    ThreadingHTTPServer((host, port), Handler).serve_forever()
