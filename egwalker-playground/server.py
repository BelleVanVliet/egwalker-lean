
"""HTTP server for the Eg-walker playground.

Every document it reports (each replica's text, the merged document, the
replay trace and the character records) is computed by the compiled, verified
Lean Eg-walker executable through ``lean_engine.LeanEngine``. This file keeps
the replicas' event logs, turns text edits into insert/delete events, and
exchanges events between replicas. It is not verified.
"""

from collections import OrderedDict
from difflib import SequenceMatcher
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import json
import os
import secrets
import sys
import threading
import time
import traceback

from lean_engine import Event, EngineUnavailable, LeanEngine, LeanRejected


ROOT = Path(__file__).parent / "static"
LOCK = threading.RLock()
MAX_REPLICAS = 8
MAX_TEXT = 400
MAX_BODY = 10_000
# Every request replays whole event logs, and the list-based Lean engine is
# not built for long histories; reset the playground past this size.
MAX_EVENTS = int(os.environ.get("PLAYGROUND_MAX_EVENTS", "600"))
# The step-by-step replay trace costs a second full Lean replay, so it is
# only produced for histories up to this size.
TRACE_LIMIT = int(os.environ.get("PLAYGROUND_TRACE_LIMIT", "300"))
# Each browser gets its own playground (an HttpOnly session cookie), so
# visitors of a shared deployment do not edit each other's replicas. All
# sessions share one Lean process; the least recently used are dropped.
MAX_SESSIONS = int(os.environ.get("PLAYGROUND_MAX_SESSIONS", "200"))
COOKIE = "egwalker_playground"


class Playground:
    def __init__(self, engine=None):
        self.engine = engine or LeanEngine()
        self.reset()

    def replay(self, events, with_trace=False):
        """Merge an event set with Lean. Rejections raise ``LeanRejected``."""
        return self.engine.replay(events, trace=with_trace)

    def reset(self, initial_text=""):
        if not isinstance(initial_text, str) or len(initial_text) > MAX_TEXT:
            raise ValueError("Invalid initial document")

        self.initial_text = initial_text
        self.initial_events = {}

        # Create one shared causal history for the initial document.
        parents = ()
        for i, char in enumerate(initial_text, start=1):
            eid = ("INIT", i)
            event = Event(eid, parents, "insert", i - 1, char)
            self.initial_events[eid] = event
            parents = (eid,)

        self.logs = {
            "A": dict(self.initial_events),
            "B": dict(self.initial_events),
        }
        self.seqs = {"A": 0, "B": 0}
        self.online = {"A": True, "B": True}
        self.actions = ["Initialized shared document"]

    def text(self, replica):
        # An online replica's log becomes the shared history that the state
        # response replays with a trace, so ask for the trace now: the same
        # Lean answer then serves the edit check, synchronization and state.
        log = self.logs[replica]
        traced = self.online[replica] and len(log) <= TRACE_LIMIT
        return self.replay(log, with_trace=traced)["text"]

    def online_replicas(self):
        return [
            replica
            for replica, connected in self.online.items()
            if connected
        ]

    def shared_online_log(self):
        result = {}
        for replica in self.online_replicas():
            result.update(self.logs[replica])
        return result

    def synchronize(self):
        """Exchange all known events among online replicas."""
        connected = self.online_replicas()

        if not connected:
            return

        union = self.shared_online_log()

        # Validate with Lean before updating any replica.
        self.replay(union)

        for replica in connected:
            self.logs[replica] = dict(union)

    def add_replica(self):
        if len(self.logs) >= MAX_REPLICAS:
            raise ValueError(
                f"Maximum of {MAX_REPLICAS} replicas reached"
            )

        number = 0
        while True:
            number += 1
            replica = chr(ord("A") + number - 1)
            if replica not in self.logs:
                break

        # New replicas join the current shared online history.
        # Private offline edits are not included.
        initial = self.shared_online_log()

        if not initial:
            initial = dict(self.initial_events)

        self.logs[replica] = dict(initial)
        self.seqs.setdefault(replica, 0)
        self.online[replica] = True

        self.actions.append(f"Replica {replica} joined")
        self.synchronize()

        return replica


    def remove_replica(self, replica):
        if replica not in self.logs:
            raise ValueError("Unknown replica")

        if len(self.logs) <= 1:
            raise ValueError("At least one replica must remain")

        del self.logs[replica]
        del self.online[replica]

        # Keep the sequence counter to avoid reusing event IDs.
        # This matters if the replica ID is assigned again.
        self.actions.append(f"Replica {replica} removed")


    def set_online(self, replica, connected):
        if replica not in self.logs:
            raise ValueError("Unknown replica")

        if not isinstance(connected, bool):
            raise ValueError("Online status must be a boolean")

        previous = self.online[replica]
        self.online[replica] = connected

        if connected:
            # Reconnection exchanges accumulated offline events.
            try:
                self.synchronize()
            except Exception:
                self.online[replica] = previous
                raise

        label = "online" if connected else "offline"
        self.actions.append(f"Replica {replica} went {label}")

    def edit(self, replica, target):
        if replica not in self.logs:
            raise ValueError("Unknown replica")

        if not isinstance(target, str) or len(target) > MAX_TEXT:
            raise ValueError(
                f"Text must contain at most {MAX_TEXT} characters"
            )

        original = self.text(replica)

        # Keep a snapshot so unsuccessful edits cannot damage history.
        previous_log = dict(self.logs[replica])
        previous_seq = self.seqs[replica]

        matcher = SequenceMatcher(
            a=original,
            b=target,
            autojunk=False,
        )

        offset = 0
        changes = 0

        # Positions are relative to this replica's own current document
        # (computed by Lean above), and each new event's parents are the
        # replica's frontier: the events it has seen.
        try:
            parents = self._frontier(replica)

            for tag, i1, i2, j1, j2 in matcher.get_opcodes():
                pos = i1 + offset

                if tag in ("replace", "delete"):
                    for _ in range(i2 - i1):
                        parents = self._append(replica, parents, "delete", pos)
                        changes += 1

                    offset -= i2 - i1

                if tag in ("replace", "insert"):
                    for char in target[j1:j2]:
                        parents = self._append(replica, parents, "insert", pos, char)
                        pos += 1
                        offset += 1
                        changes += 1

                if changes > 600:
                    raise ValueError("Too many events in one edit")

            known = set()
            for log in self.logs.values():
                known.update(log)

            if len(known) > MAX_EVENTS:
                raise ValueError(
                    f"History limit of {MAX_EVENTS} events reached; "
                    "press Reset to start a new document"
                )

            # Lean replays the replica's whole history, including the new
            # events; the result must be exactly the text that was typed.
            actual = self.text(replica)

            if actual != target:
                raise ValueError(
                    f"Local replay disagreement: "
                    f"expected {target!r}, got {actual!r}"
                )

            # Online edits are immediately propagated.
            if self.online[replica]:
                self.synchronize()

        except Exception:
            self.logs[replica] = previous_log
            self.seqs[replica] = previous_seq
            raise

        self.actions.append(
            f"{replica} edited: {original!r} -> {target!r}"
        )

    def _frontier(self, replica):
        """The events of the replica's log that no other event depends on."""
        local = self.logs[replica]
        frontier = set(local)

        for event in local.values():
            frontier.difference_update(event.parents)

        return tuple(sorted(frontier))

    def _append(self, replica, parents, kind, pos, char=""):
        """Add one local event after ``parents``; returns the new frontier."""
        self.seqs[replica] += 1
        eid = (replica, self.seqs[replica])

        self.logs[replica][eid] = Event(eid, parents, kind, pos, char)

        return (eid,)

    def merge(self):
        """Explicitly exchange events among every replica."""
        union = {}

        for log in self.logs.values():
            union.update(log)

        result = self.replay(union)["text"]

        for replica in self.logs:
            self.logs[replica] = dict(union)

        self.actions.append(
            f"Manually merged all replicas -> {result!r}"
        )

        return result

    def state(self):
        replicas = {}

        union = {}

        started = time.perf_counter()
        calls_before = self.engine.stats["lean_calls"]

        for replica, log in self.logs.items():
            result = self.replay(log)

            replicas[replica] = {
                "id": replica,
                "text": result["text"],
                "online": self.online[replica],
                "event_count": len(log),
            }

            union.update(log)

        traced = len(union) <= TRACE_LIMIT
        merged = self.replay(union, with_trace=traced)
        elapsed = (time.perf_counter() - started) * 1000

        events = [
            event.json()
            for event in sorted(
                union.values(),
                key=lambda event: event.id,
            )
        ]

        result = {
            "replicas": replicas,
            "initial_text": self.initial_text,
            "merged_preview": merged["text"],
            "synced": all(
                log == next(iter(self.logs.values()))
                for log in self.logs.values()
            ),
            "events": events,
            "trace": merged.get("trace", []),
            "trace_omitted": not traced,
            "trace_limit": TRACE_LIMIT,
            "records": merged["records"],
            "actions": self.actions[-20:],
            "max_replicas": MAX_REPLICAS,
            "max_events": MAX_EVENTS,
            "engine": {
                "name": "Lean replayFastState",
                "verified": "replayFastState = replayEgWalkerState on valid graphs "
                            "(fast_replay_eq); strong list specification "
                            "(egWalker_satisfies_strong_list_spec)",
                "merge_ms": merged["lean_ms"],
                "merge_cached": merged["cached"],
                "state_ms": round(elapsed, 2),
                "lean_calls": self.engine.stats["lean_calls"] - calls_before,
            },
        }

        # Retain compatibility with the old two-editor frontend.
        first = next(iter(replicas.values()))
        result.update({
            "alice": replicas.get("A", first)["text"],
            "bob": replicas.get("B", first)["text"],
            "count_a": replicas.get("A", first)["event_count"],
            "count_b": replicas.get("B", first)["event_count"],
        })

        return result


ENGINE = None  # created in main(), so importing this module never starts Lean
SESSIONS = OrderedDict()


def session_for(cookie_header):
    """Return (session id, playground, is_new) for a request's Cookie header."""
    sid = None
    if cookie_header:
        jar = SimpleCookie()
        try:
            jar.load(cookie_header)
        except Exception:
            jar = {}
        if COOKIE in jar:
            sid = jar[COOKIE].value
    if sid in SESSIONS:
        SESSIONS.move_to_end(sid)
        return sid, SESSIONS[sid], False
    sid = secrets.token_urlsafe(18)
    SESSIONS[sid] = Playground(engine=ENGINE)
    while len(SESSIONS) > MAX_SESSIONS:
        SESSIONS.popitem(last=False)
    return sid, SESSIONS[sid], True


class Handler(BaseHTTPRequestHandler):
    new_session = None

    def world(self):
        sid, playground, is_new = session_for(self.headers.get("Cookie"))
        self.new_session = sid if is_new else None
        return playground

    def respond(self, status, obj):
        content = json.dumps(
            obj,
            ensure_ascii=False,
        ).encode("utf8")

        self.send_response(status)
        self.send_header(
            "Content-Type",
            "application/json; charset=utf-8",
        )
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        if self.new_session:
            self.send_header(
                "Set-Cookie",
                f"{COOKIE}={self.new_session}; Path=/; HttpOnly; SameSite=Lax",
            )
        self.end_headers()
        self.wfile.write(content)

    def log_message(self, format, *args):
        # Keep the console readable: log errors only.
        if args and str(args[1] if len(args) > 1 else "").startswith(("4", "5")):
            super().log_message(format, *args)

    def fail(self, exc):
        """Map an exception to an HTTP error; never fall back to another engine."""
        if isinstance(exc, LeanRejected):
            return self.respond(400, {"error": f"Rejected by Lean: {exc}"})
        if isinstance(exc, EngineUnavailable):
            return self.respond(503, {"error": str(exc)})
        if isinstance(exc, (ValueError, TypeError, KeyError)):
            return self.respond(400, {"error": str(exc)})
        traceback.print_exc()
        return self.respond(500, {"error": "Internal server error"})

    def do_GET(self):
        if self.path == "/api/state":
            try:
                with LOCK:
                    return self.respond(200, self.world().state())
            except Exception as exc:
                return self.fail(exc)

        if self.path == "/healthz":
            try:
                with LOCK:
                    ENGINE.replay([])
                return self.respond(200, {"ok": True, "engine": "lean"})
            except Exception as exc:
                return self.fail(exc)

        filename = (
            "index.html"
            if self.path in ("/", "/index.html")
            else self.path.lstrip("/")
        )

        if filename not in (
            "index.html",
            "style.css",
            "app.js",
            "c2.js",
            # Only redistributable datasets (DATASET_ATTRIBUTION.md); A1/A2
            # replays are never served even if generated locally.
            "c2_replay.json",
            "s1_replay.json",
        ):
            return self.send_error(404)

        file_path = ROOT / filename
        if not file_path.is_file():
            return self.send_error(404)
        content = file_path.read_bytes()

        if filename.endswith(".html"):
            mimetype = "text/html"
        elif filename.endswith(".css"):
            mimetype = "text/css"
        elif filename.endswith(".json"):
            mimetype = "application/json"
        else:
            mimetype = "application/javascript"

        self.send_response(200)
        self.send_header(
            "Content-Type",
            mimetype + "; charset=utf-8",
        )
        self.send_header("Content-Length", str(len(content)))
        self.end_headers()
        self.wfile.write(content)

    def do_POST(self):
        endpoints = (
            "/api/edit",
            "/api/merge",
            "/api/reset",
            "/api/add-replica",
            "/api/set-online",
            "/api/remove-replica",
        )

        if self.path not in endpoints:
            return self.send_error(404)

        try:
            size = int(
                self.headers.get("Content-Length", "0")
            )

            if size < 0 or size > MAX_BODY:
                raise ValueError(
                    f"Request body must be at most {MAX_BODY} bytes"
                )

            payload = json.loads(
                self.rfile.read(size) or b"{}"
            )

            if not isinstance(payload, dict):
                raise ValueError("Expected JSON object")

            with LOCK:
                world = self.world()

                if self.path == "/api/edit":
                    world.edit(
                        payload.get("replica"),
                        payload.get("text"),
                    )

                elif self.path == "/api/merge":
                    world.merge()

                elif self.path == "/api/reset":
                    world.reset(
                        payload.get("initial_text", "")
                    )

                elif self.path == "/api/add-replica":
                    world.add_replica()

                elif self.path == "/api/remove-replica":
                    world.remove_replica(payload.get("replica"))

                elif self.path == "/api/set-online":
                    world.set_online(
                        payload.get("replica"),
                        payload.get("online"),
                    )

                return self.respond(200, world.state())

        except Exception as exc:
            return self.fail(exc)


def main():
    global ENGINE

    host = os.environ.get("HOST", "127.0.0.1")
    port = int(os.environ.get("PORT", "8000"))

    try:
        ENGINE = LeanEngine()
        ENGINE.replay([])  # start Lean now, so a broken binary fails here
    except (EngineUnavailable, LeanRejected, OSError) as exc:
        print(f"Cannot start: {exc}", file=sys.stderr)
        sys.exit(1)

    print(f"Eg-walker Playground: http://localhost:{port}", flush=True)
    print(f"  merge engine: verified Lean replayFastState ({ENGINE.binary})", flush=True)

    server = ThreadingHTTPServer((host, port), Handler)
    server.daemon_threads = True

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        ENGINE.close()


if __name__ == "__main__":
    main()
