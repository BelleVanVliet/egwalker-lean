"""Tests of the Lean merge engine bridge, run against the compiled Lean binary.

Build it first:  (cd lean-engine && lake build)
"""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lean_engine import (DEFAULT_BINARY, EngineUnavailable, Event, LeanEngine,
                         LeanRejected)

if not DEFAULT_BINARY.is_file():
    raise unittest.SkipTest(f"Lean engine not built ({DEFAULT_BINARY})")


def ins(r, s, parents, pos, ch):
    return Event((r, s), tuple(parents), "insert", pos, ch)


def dele(r, s, parents, pos):
    return Event((r, s), tuple(parents), "delete", pos)


def chain(replica, text, start=1, parent=None):
    """Type `text` at the end, one event per character."""
    evs, prev = [], parent
    for i, ch in enumerate(text):
        e = ins(replica, start + i, [prev] if prev else [], i, ch)
        evs.append(e)
        prev = e.id
    return evs


def random_graph(rng, replicas=3, steps=40):
    """A random valid graph: each replica edits its own view, sometimes merging."""
    events = {}
    seen = {r: set() for r in replicas_names(replicas)}
    seq = {r: 0 for r in seen}
    eng_docs = {}
    for _ in range(steps):
        r = rng.choice(list(seen))
        if rng.random() < 0.25:  # receive everything another replica has seen
            other = rng.choice(list(seen))
            seen[r] |= seen[other]
            continue
        view = {eid: events[eid] for eid in seen[r]}
        key = frozenset(view)
        doc_len = eng_docs.get(key)
        if doc_len is None:
            doc_len = len(ENGINE.replay(view)["text"]) if view else 0
            eng_docs[key] = doc_len
        frontier = set(view)
        for e in view.values():
            frontier.difference_update(e.parents)
        seq[r] += 1
        if doc_len and rng.random() < 0.3:
            e = dele(r, seq[r], sorted(frontier), rng.randrange(doc_len))
        else:
            e = ins(r, seq[r], sorted(frontier), rng.randrange(doc_len + 1),
                    rng.choice("abcdefgh"))
        events[e.id] = e
        seen[r].add(e.id)
    return events


def replicas_names(n):
    return [chr(ord("A") + i) for i in range(n)]


ENGINE = None


def setUpModule():
    global ENGINE
    ENGINE = LeanEngine()


def tearDownModule():
    ENGINE.close()


class LeanEngineTests(unittest.TestCase):
    def test_sequential_typing_and_deletion(self):
        evs = chain("A", "hello")
        evs.append(dele("A", 6, [("A", 5)], 0))
        evs.append(ins("A", 7, [("A", 6)], 0, "j"))
        out = ENGINE.replay(evs, trace=True)
        self.assertEqual(out["text"], "jello")
        self.assertEqual([t["effect"] for t in out["trace"]][-3:], ["hello", "ello", "jello"])
        self.assertEqual(out["trace"][5]["target"], "A:1")  # the deletion hit 'h'

    def test_concurrent_insertions_keep_both_and_are_deterministic(self):
        base = chain("INIT", "ac")
        a = ins("A", 1, [("INIT", 2)], 1, "X")
        b = ins("B", 1, [("INIT", 2)], 1, "Y")
        one = ENGINE.replay(base + [a, b], keep_order=True)["text"]
        two = ENGINE.replay([b, a] + base[::-1], keep_order=True)["text"]
        self.assertEqual(one, two)
        self.assertIn(one, ("aXYc", "aYXc"))

    def test_concurrent_deletion_of_the_same_character(self):
        base = chain("INIT", "abc")
        a = dele("A", 1, [("INIT", 3)], 1)
        b = dele("B", 1, [("INIT", 3)], 1)
        out = ENGINE.replay(base + [a, b])
        self.assertEqual(out["text"], "ac")
        b_record = next(r for r in out["records"] if r["id"] == "INIT:2")
        self.assertFalse(b_record["visible"])
        self.assertEqual(b_record["deleted_by"], ["A:1", "B:1"])

    def test_deletion_index_is_relative_to_the_authors_version(self):
        base = chain("INIT", "abc")
        a = ins("A", 1, [("INIT", 3)], 0, "X")       # A: "Xabc"
        b = dele("B", 1, [("INIT", 3)], 1)           # B deletes 'b' in "abc"
        self.assertEqual(ENGINE.replay(base + [a, b])["text"], "Xac")

    def test_concurrent_delete_and_insert(self):
        base = chain("INIT", "abc")
        a = dele("A", 1, [("INIT", 3)], 1)           # delete 'b'
        b = ins("B", 1, [("INIT", 3)], 2, "Z")       # insert after 'b'
        self.assertEqual(ENGINE.replay(base + [a, b])["text"], "aZc")

    def test_input_permutation_independence_random(self):
        rng = random.Random(5535)
        for trial in range(25):
            graph = random_graph(rng, replicas=rng.randint(2, 4), steps=rng.randint(5, 35))
            evs = list(graph.values())
            reference = ENGINE.replay(evs, keep_order=True)
            for _ in range(4):
                rng.shuffle(evs)
                again = ENGINE.replay(evs, keep_order=True)
                self.assertEqual(again["text"], reference["text"], f"trial {trial}")
                self.assertEqual(again["records"], reference["records"], f"trial {trial}")

    def test_fast_engine_agrees_with_basic_engine(self):
        rng = random.Random(7)
        for _ in range(15):
            graph = random_graph(rng, replicas=3, steps=rng.randint(5, 30))
            fast = ENGINE.replay(graph)
            basic = ENGINE.replay(graph, engine="basic")
            self.assertEqual(fast["text"], basic["text"])
            self.assertEqual(fast["records"], basic["records"])

    def test_trace_ends_in_the_merged_document(self):
        rng = random.Random(11)
        graph = random_graph(rng, replicas=3, steps=30)
        out = ENGINE.replay(graph, trace=True)
        self.assertEqual(len(out["trace"]), len(graph))
        self.assertEqual(out["trace"][-1]["effect"], out["text"])

    def test_invalid_graphs_are_rejected(self):
        with self.assertRaises(LeanRejected):           # missing parent
            ENGINE.replay([ins("A", 1, [("B", 9)], 0, "x")])
        with self.assertRaises(LeanRejected):           # insertion index out of range
            ENGINE.replay([ins("A", 1, [], 1, "x")])
        with self.assertRaises(LeanRejected):           # deletion in an empty document
            ENGINE.replay([dele("A", 1, [], 0)])
        a1 = ins("A", 1, [("A", 2)], 0, "x")
        a2 = ins("A", 2, [("A", 1)], 0, "y")
        with self.assertRaises(LeanRejected):           # cycle
            ENGINE.replay([a1, a2])
        with self.assertRaises(LeanRejected):           # duplicate ID
            ENGINE.replay([ins("A", 1, [], 0, "x"), ins("A", 1, [], 0, "y")], keep_order=True)
        # the engine keeps working after rejections
        self.assertEqual(ENGINE.replay(chain("A", "ok"))["text"], "ok")

    def test_unicode_round_trip(self):
        self.assertEqual(ENGINE.replay(chain("A", "é→😀\n\"\\"))["text"], "é→😀\n\"\\")

    def test_missing_binary_fails_loudly(self):
        with self.assertRaises(EngineUnavailable):
            LeanEngine(binary=ROOT / "does-not-exist")

    def test_timeout_restarts_the_engine(self):
        engine = LeanEngine(timeout=0.000001)
        try:
            with self.assertRaises(EngineUnavailable):
                engine.replay(chain("A", "x" * 300))
            engine.timeout = 10
            self.assertEqual(engine.replay(chain("A", "ok"))["text"], "ok")
        finally:
            engine.close()

    def test_crashed_engine_is_restarted(self):
        engine = LeanEngine()
        try:
            engine.replay(chain("A", "a"))
            engine.proc.kill()
            engine.proc.wait()
            self.assertEqual(engine.replay(chain("A", "b"))["text"], "b")
        finally:
            engine.close()


if __name__ == "__main__":
    unittest.main()
