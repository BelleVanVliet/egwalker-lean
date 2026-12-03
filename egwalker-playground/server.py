
"""Local HTTP server for an educational Eg-walker collaborative editor."""

from difflib import SequenceMatcher
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import json
import threading

from egwalker import Event, replay


ROOT = Path(__file__).parent / "static"
LOCK = threading.RLock()
MAX_REPLICAS = 8
MAX_TEXT = 400


class Playground:
    def __init__(self):
        self.reset()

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
        return replay(self.logs[replica], with_trace=False)["text"]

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

        # Validate before updating any replica.
        replay(union, with_trace=False)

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

        try:
            for tag, i1, i2, j1, j2 in matcher.get_opcodes():
                pos = i1 + offset

                if tag in ("replace", "delete"):
                    for _ in range(i2 - i1):
                        self._append(replica, "delete", pos)
                        changes += 1

                    offset -= i2 - i1

                if tag in ("replace", "insert"):
                    for char in target[j1:j2]:
                        self._append(replica, "insert", pos, char)
                        pos += 1
                        offset += 1
                        changes += 1

                if changes > 600:
                    raise ValueError("Too many events in one edit")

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

    def _append(self, replica, kind, pos, char=""):
        local = self.logs[replica]

        frontier = set(local)

        for event in local.values():
            frontier.difference_update(event.parents)

        self.seqs[replica] += 1
        eid = (replica, self.seqs[replica])

        local[eid] = Event(
            eid,
            tuple(sorted(frontier)),
            kind,
            pos,
            char,
        )

        # Validate each new operation against its causal context.
        replay(local, with_trace=False)

    def merge(self):
        """Explicitly exchange events among every replica."""
        union = {}

        for log in self.logs.values():
            union.update(log)

        result = replay(union, with_trace=False)["text"]

        for replica in self.logs:
            self.logs[replica] = dict(union)

        self.actions.append(
            f"Manually merged all replicas -> {result!r}"
        )

        return result

    def state(self):
        replicas = {}

        union = {}

        for replica, log in self.logs.items():
            result = replay(log, with_trace=False)

            replicas[replica] = {
                "id": replica,
                "text": result["text"],
                "online": self.online[replica],
                "event_count": len(log),
            }

            union.update(log)

        merged = replay(union)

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
            "trace": merged["trace"],
            "records": merged["records"],
            "actions": self.actions[-20:],
            "max_replicas": MAX_REPLICAS,
        }

        # Retain compatibility with the old two-editor frontend.
        result.update({
            "alice": replicas["A"]["text"],
            "bob": replicas["B"]["text"],
            "count_a": replicas["A"]["event_count"],
            "count_b": replicas["B"]["event_count"],
        })

        return result


world = Playground()


class Handler(BaseHTTPRequestHandler):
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
        self.end_headers()
        self.wfile.write(content)

    def do_GET(self):
        if self.path == "/api/state":
            with LOCK:
                return self.respond(200, world.state())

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
            "c2_replay.json",
            "s1_replay.json",
            "a1_replay.json",
            "a2_replay.json",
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

            if size < 0 or size > 10000:
                raise ValueError("Invalid request size")

            payload = json.loads(
                self.rfile.read(size) or b"{}"
            )

            if not isinstance(payload, dict):
                raise ValueError("Expected JSON object")

            with LOCK:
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

        except (ValueError, TypeError, KeyError) as exc:
            return self.respond(400, {"error": str(exc)})


if __name__ == "__main__":
    print(
        "Eg-walker Playground: http://localhost:8000",
        flush=True,
    )

    ThreadingHTTPServer(
        ("127.0.0.1", 8000),
        Handler,
    ).serve_forever()
