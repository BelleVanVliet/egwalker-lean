"""Bridge from the playground server to the compiled Lean merge engine.

Every document the playground shows is computed by the Lean executable
``lean-engine/.lake/build/bin/playground-engine`` (``PlaygroundEngine.lean``),
which runs the verified ``replayFastState``. This module only translates
events to JSON, talks to that process over stdin/stdout, and caches answers.
It is not verified, and there is deliberately no Python fallback: if Lean is
unavailable or rejects a graph, the request fails with an error.
"""

from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass
from pathlib import Path
import json
import os
import selectors
import subprocess
import threading
import time

HERE = Path(__file__).resolve().parent
DEFAULT_BINARY = HERE / "lean-engine" / ".lake" / "build" / "bin" / "playground-engine"

EventId = tuple[str, int]


@dataclass(frozen=True)
class Event:
    """One edit, in the playground's naming: replica name and sequence number."""

    id: EventId
    parents: tuple[EventId, ...]
    kind: str  # "insert" or "delete"
    pos: int
    char: str = ""

    def json(self):
        return {
            "id": fmt(self.id),
            "parents": [fmt(p) for p in self.parents],
            "kind": self.kind,
            "pos": self.pos,
            "char": self.char,
        }


def fmt(eid: EventId) -> str:
    return f"{eid[0]}:{eid[1]}"


# Lean event IDs are pairs of natural numbers. The shared initial document is
# replica 0; replicas "A".."Z" are 1..26. The mapping is injective, so event
# identities are preserved exactly.
def replica_number(name: str) -> int:
    if name == "INIT":
        return 0
    if len(name) == 1 and "A" <= name <= "Z":
        return ord(name) - ord("A") + 1
    raise ValueError(f"Unsupported replica name {name!r}")


def replica_name(number: int) -> str:
    return "INIT" if number == 0 else chr(ord("A") + number - 1)


def to_lean(eid: EventId) -> list[int]:
    return [replica_number(eid[0]), eid[1]]


def from_lean(pair) -> EventId:
    return (replica_name(pair[0]), pair[1])


def event_json(ev: Event) -> dict:
    out = {"r": replica_number(ev.id[0]), "s": ev.id[1], "p": [to_lean(p) for p in ev.parents]}
    if ev.kind == "insert":
        out["ins"] = ev.pos
        out["ch"] = ev.char
    elif ev.kind == "delete":
        out["del"] = ev.pos
    else:
        raise ValueError(f"Unknown event kind {ev.kind!r}")
    return out


class LeanRejected(ValueError):
    """Lean's replay returned ``none``: the graph or an index is invalid."""


class EngineUnavailable(RuntimeError):
    """The Lean process is missing, crashed or timed out."""


class LeanEngine:
    """A persistent ``playground-engine`` process; one request at a time."""

    def __init__(self, binary=None, timeout=None, engine="fast", cache_size=256):
        self.binary = Path(binary or os.environ.get("EGWALKER_ENGINE") or DEFAULT_BINARY)
        self.timeout = float(timeout or os.environ.get("LEAN_TIMEOUT_SECONDS", "10"))
        self.engine = engine
        self.cache: OrderedDict = OrderedDict()
        self.cache_size = cache_size
        self.lock = threading.Lock()
        self.proc = None
        self.next_id = 0
        self.stats = {"lean_calls": 0, "cache_hits": 0, "lean_ms_total": 0.0, "last_lean_ms": None}
        if not self.binary.is_file():
            raise EngineUnavailable(
                f"Lean merge engine not found at {self.binary}. Build it with:\n"
                f"  (cd {HERE / 'lean-engine'} && lake build)"
            )

    # -- process management ------------------------------------------------
    def _start(self):
        self.proc = subprocess.Popen(
            [str(self.binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=None, bufsize=0,
        )
        self._buffer = b""

    def _stop(self):
        if self.proc is not None:
            try:
                self.proc.kill()
                self.proc.wait(timeout=2)
            except Exception:
                pass
            for pipe in (self.proc.stdin, self.proc.stdout):
                try:
                    pipe.close()
                except Exception:
                    pass
        self.proc = None

    def close(self):
        with self.lock:
            self._stop()

    def _roundtrip(self, request: dict) -> dict:
        if self.proc is None or self.proc.poll() is not None:
            self._start()
        line = (json.dumps(request, ensure_ascii=False, separators=(",", ":")) + "\n").encode()
        try:
            self.proc.stdin.write(line)
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError) as exc:
            self._stop()
            raise EngineUnavailable(f"Lean engine is not running: {exc}") from exc
        deadline = time.monotonic() + self.timeout
        fd = self.proc.stdout.fileno()
        with selectors.DefaultSelector() as sel:
            sel.register(fd, selectors.EVENT_READ)
            while b"\n" not in self._buffer:
                remaining = deadline - time.monotonic()
                if remaining <= 0 or not sel.select(remaining):
                    self._stop()
                    raise EngineUnavailable(
                        f"Lean merge timed out after {self.timeout:g} s "
                        f"({len(request['events'])} events); the engine was restarted")
                chunk = os.read(fd, 1 << 20)
                if not chunk:
                    self._stop()
                    raise EngineUnavailable("Lean engine exited unexpectedly")
                self._buffer += chunk
        raw, self._buffer = self._buffer.split(b"\n", 1)
        return json.loads(raw)

    # -- public API -----------------------------------------------------------
    def replay(self, events: dict[EventId, Event] | list[Event], trace=False,
               keep_order=False, engine=None) -> dict:
        """Merge an event set with Lean. Returns text, records and optionally trace.

        Events are sent in sorted ID order, so a request is a function of the
        event *set* and caching by that set is exact. (The result is also
        proved independent of input order: ``replay_input_permutation``.)
        """
        evs = list(events.values() if isinstance(events, dict) else events)
        if not keep_order:
            evs.sort(key=lambda e: e.id)
        key = (trace, tuple(evs))
        if engine not in (None, self.engine):
            keep_order = True  # tests only: compare the two Lean engines
        with self.lock:
            if keep_order:  # tests only: send exactly this order, bypass the cache
                return self._call(evs, trace, engine)
            # A traced answer also answers the untraced request.
            for k in ((trace, key[1]), (True, key[1])):
                if k in self.cache:
                    self.cache.move_to_end(k)
                    self.stats["cache_hits"] += 1
                    return dict(self.cache[k], cached=True)
            result = self._call(evs, trace)
            self.cache[key] = result
            if len(self.cache) > self.cache_size:
                self.cache.popitem(last=False)
            return result

    def _call(self, evs: list[Event], trace: bool, engine: str | None = None) -> dict:
        self.next_id += 1
        payload = {"id": self.next_id, "engine": engine or self.engine, "trace": trace,
                   "events": [event_json(e) for e in evs]}
        started = time.perf_counter()
        answer = self._roundtrip(payload)
        ms = (time.perf_counter() - started) * 1000
        self.stats["lean_calls"] += 1
        self.stats["lean_ms_total"] += ms
        self.stats["last_lean_ms"] = round(ms, 2)
        if answer.get("id") != self.next_id:
            self._stop()
            raise EngineUnavailable("Lean engine answered out of order; restarted")
        if not answer.get("ok"):
            raise LeanRejected(answer.get("error", "Lean replay failed"))
        result = self._decode(answer, {e.id: e for e in evs})
        result["lean_ms"] = round(ms, 2)
        result["cached"] = False
        return result

    @staticmethod
    def _decode(answer: dict, by_id: dict[EventId, Event]) -> dict:
        deleted_by: dict[EventId, list[EventId]] = {}
        for deletion, target in answer["deletions"]:
            deleted_by.setdefault(from_lean(target), []).append(from_lean(deletion))
        records = []
        for rec in answer["records"]:
            rid = from_lean(rec["id"])
            records.append({
                "id": fmt(rid),
                "char": rec["ch"],
                "left": fmt(from_lean(rec["left"])) if rec["left"] else None,
                "visible": rec["visible"],
                "deleted_by": [fmt(d) for d in sorted(deleted_by.get(rid, []))],
            })
        result = {"text": answer["text"], "records": records, "engine": answer["engine"]}
        if "trace" in answer:
            result["trace"] = [{
                "event": by_id[from_lean(step["id"])].json(),
                "retreat": [fmt(from_lean(x)) for x in step["retreat"]],
                "advance": [fmt(from_lean(x)) for x in step["advance"]],
                "target": fmt(from_lean(step["target"])),
                "effect": step["effect"],
                "prepare_count": step["prepare"],
            } for step in answer["trace"]]
        return result
