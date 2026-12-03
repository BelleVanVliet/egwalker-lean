"""End-to-end tests of the playground server with the compiled Lean engine.

Build it first:  (cd lean-engine && lake build)
"""
import json
import random
import sys
import threading
import time
import unittest
import http.cookiejar
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lean_engine import DEFAULT_BINARY, LeanEngine, LeanRejected

if not DEFAULT_BINARY.is_file():
    raise unittest.SkipTest(f"Lean engine not built ({DEFAULT_BINARY})")

import server
from server import Playground

ENGINE = None


def setUpModule():
    global ENGINE
    ENGINE = LeanEngine()


def tearDownModule():
    ENGINE.close()


def fresh(initial=""):
    p = Playground(engine=ENGINE)
    if initial:
        p.reset(initial)
    return p


def all_texts(p):
    return {r: p.text(r) for r in p.logs}


class PlaygroundTests(unittest.TestCase):
    def test_sequential_editing(self):
        p = fresh()
        for target in ["hello", "hllo", "hullo", "Xhullo", "Xhu llo", ""]:
            p.edit("A", target)
            self.assertEqual(p.text("A"), target)
            self.assertEqual(p.text("B"), target)  # B is online and receives it

    def test_offline_concurrent_insertion_and_reconnection(self):
        p = fresh("ac")
        p.set_online("B", False)
        p.edit("A", "aXc")
        p.edit("B", "aYc")
        self.assertEqual((p.text("A"), p.text("B")), ("aXc", "aYc"))
        p.set_online("B", True)
        merged = p.text("A")
        self.assertEqual(p.text("B"), merged)
        self.assertIn(merged, ("aXYc", "aYXc"))
        self.assertTrue(p.state()["synced"])

    def test_concurrent_deletions(self):
        p = fresh("abcd")
        p.set_online("B", False)
        p.edit("A", "acd")    # delete b
        p.edit("B", "ab")     # delete c and d
        p.set_online("B", True)
        self.assertEqual(all_texts(p), {"A": "a", "B": "a"})

    def test_offline_deletion_uses_the_replicas_own_indices(self):
        p = fresh("abc")
        p.set_online("B", False)
        p.edit("A", "XYabc")  # shifts every index on A
        p.edit("B", "ac")     # B deletes 'b' at index 1 of its own "abc"
        p.set_online("B", True)
        self.assertEqual(p.text("A"), "XYac")
        self.assertEqual(p.text("B"), "XYac")

    def test_divergent_histories_with_many_edits(self):
        p = fresh("The cat")
        p.set_online("A", False)
        p.set_online("B", False)
        for t in ["The cat sat", "The cat sat.", "A cat sat."]:
            p.edit("A", t)
        for t in ["The black cat", "The black cats", "Black cats"]:
            p.edit("B", t)
        p.merge()
        texts = all_texts(p)
        self.assertEqual(texts["A"], texts["B"])
        self.assertEqual(texts["A"], ENGINE.replay(p.logs["A"])["text"])

    def test_repeated_disconnect_reconnect_cycles(self):
        p = fresh("x")
        for i in range(6):
            p.set_online("B", False)
            p.edit("A", p.text("A") + str(i))
            p.edit("B", "b" + p.text("B"))
            p.set_online("B", True)
            self.assertEqual(p.text("A"), p.text("B"))
        self.assertEqual(sorted(p.text("A")), sorted("bbbbbbx012345"))

    def test_multiple_replicas_converge_randomized(self):
        rng = random.Random(2025)
        for trial in range(4):
            p = fresh("seed")
            while len(p.logs) < 5:
                p.add_replica()
            names = list(p.logs)
            for _ in range(40):
                r = rng.choice(names)
                roll = rng.random()
                if roll < 0.2:
                    p.set_online(r, not p.online[r])
                    continue
                text = p.text(r)
                i = rng.randrange(len(text) + 1)
                if text and roll < 0.45:
                    text = text[:i] + text[i + 1:]
                else:
                    text = text[:i] + rng.choice("xyz!") + text[i:]
                p.edit(r, text)
                self.assertEqual(p.text(r), text)
            for r in names:
                if not p.online[r]:
                    p.set_online(r, True)
            texts = set(all_texts(p).values())
            self.assertEqual(len(texts), 1, f"trial {trial}: {texts}")
            merged = texts.pop()
            # Lean gives the same merged text for any order of the event list.
            events = list(p.logs[names[0]].values())
            for _ in range(3):
                rng.shuffle(events)
                self.assertEqual(ENGINE.replay(events, keep_order=True)["text"], merged)

    def test_state_is_produced_by_lean(self):
        p = fresh("ab")
        p.set_online("B", False)
        p.edit("A", "abX")
        p.edit("B", "Yab")
        state = p.state()
        union = {}
        for log in p.logs.values():
            union.update(log)
        direct = ENGINE.replay(list(union.values()), trace=True, keep_order=True)
        self.assertEqual(state["merged_preview"], direct["text"])
        self.assertEqual(state["records"], direct["records"])
        self.assertEqual(state["trace"], direct["trace"])
        self.assertEqual(state["engine"]["name"], "Lean replayFastState")

    def test_invalid_input(self):
        p = fresh()
        with self.assertRaises(ValueError):
            p.edit("Q", "x")                       # unknown replica
        with self.assertRaises(ValueError):
            p.edit("A", "x" * (server.MAX_TEXT + 1))
        with self.assertRaises(ValueError):
            p.set_online("A", "yes")
        # A corrupted event log is rejected by Lean and leaves state unchanged.
        p.edit("A", "ok")
        p.set_online("B", False)
        p.logs["B"][("B", 99)] = server.Event(("B", 99), (("Z", 1),), "insert", 0, "!")
        snapshot = {r: dict(log) for r, log in p.logs.items()}
        with self.assertRaises(LeanRejected):
            p.set_online("B", True)            # the union is validated first
        self.assertEqual(p.logs, snapshot)     # no replica was changed
        self.assertFalse(p.online["B"])
        self.assertEqual(p.text("A"), "ok")

    def test_rapid_consecutive_edits(self):
        p = fresh()
        text = ""
        started = time.perf_counter()
        for ch in "The quick brown fox jumps over the lazy dog":
            text += ch
            p.edit("A", text)
            p.state()
        per_edit = (time.perf_counter() - started) / len(text) * 1000
        self.assertEqual(p.text("B"), text)
        self.assertLess(per_edit, 500, f"{per_edit:.1f} ms per edit")


class HttpTests(unittest.TestCase):
    """The real HTTP handler, on an ephemeral port."""

    @classmethod
    def setUpClass(cls):
        server.ENGINE = ENGINE
        cls.opener = urllib.request.build_opener(
            urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
        cls.httpd = ThreadingHTTPServer(("127.0.0.1", 0), server.Handler)
        cls.base = f"http://127.0.0.1:{cls.httpd.server_address[1]}"
        cls.thread = threading.Thread(target=cls.httpd.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.httpd.shutdown()
        cls.httpd.server_close()

    def call(self, path, body=None, raw=None):
        data = raw if raw is not None else (json.dumps(body).encode() if body is not None else None)
        req = urllib.request.Request(self.base + path, data=data, method="POST" if data is not None else "GET")
        try:
            with self.opener.open(req, timeout=30) as r:
                return r.status, json.loads(r.read())
        except urllib.error.HTTPError as e:
            raw = e.read()
            try:
                return e.code, json.loads(raw or b"{}")
            except ValueError:
                return e.code, {"html": raw.decode(errors="replace")}

    def test_http_flow(self):
        self.assertEqual(self.call("/api/reset", {"initial_text": "hi"})[0], 200)
        self.assertEqual(self.call("/healthz")[1], {"ok": True, "engine": "lean"})
        self.call("/api/set-online", {"replica": "B", "online": False})
        self.call("/api/edit", {"replica": "A", "text": "hi!"})
        self.call("/api/edit", {"replica": "B", "text": "Ohi"})
        status, state = self.call("/api/set-online", {"replica": "B", "online": True})
        self.assertEqual(status, 200)
        self.assertEqual(state["replicas"]["A"]["text"], "Ohi!")
        self.assertEqual(state["replicas"]["B"]["text"], "Ohi!")
        self.assertTrue(state["synced"])
        self.assertIn("merge_ms", state["engine"])

    def test_http_errors(self):
        self.assertEqual(self.call("/api/edit", {"replica": "Q", "text": "x"})[0], 400)
        self.assertEqual(self.call("/api/edit", raw=b"[1,2]")[0], 400)
        self.assertEqual(self.call("/api/edit", raw=b"{not json")[0], 400)
        status, body = self.call("/api/edit", raw=b"x" * (server.MAX_BODY + 1))
        self.assertEqual(status, 400)
        self.assertIn("at most", body["error"])
        self.assertEqual(self.call("/api/nope", {})[0], 404)

    def test_sessions_are_isolated(self):
        self.call("/api/reset", {"initial_text": "mine"})
        stranger = urllib.request.build_opener()  # no cookie: a new session
        with stranger.open(self.base + "/api/state", timeout=30) as r:
            theirs = json.loads(r.read())
            self.assertIn("egwalker_playground=", r.headers["Set-Cookie"])
            self.assertIn("HttpOnly", r.headers["Set-Cookie"])
        self.assertEqual(theirs["replicas"]["A"]["text"], "")
        self.assertEqual(self.call("/api/state")[1]["replicas"]["A"]["text"], "mine")

    def test_concurrent_http_edits_are_serialized(self):
        self.call("/api/reset", {"initial_text": ""})
        self.call("/api/add-replica", {})
        errors = []

        def typist(replica, word):
            for i in range(1, len(word) + 1):
                status, body = self.call("/api/edit", {"replica": replica, "text": word[:i]})
                if status != 200:
                    errors.append(body)

        # Each replica types into the shared document; edits interleave.
        threads = [threading.Thread(target=typist, args=(r, w))
                   for r, w in (("A", "alpha"), ("B", "beta"), ("C", "gamma"))]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        status, state = self.call("/api/state")
        self.assertEqual(status, 200)
        self.assertEqual(errors, [])
        finals = {r["text"] for r in state["replicas"].values()}
        self.assertEqual(len(finals), 1)
        self.assertTrue(state["synced"])


if __name__ == "__main__":
    unittest.main()
