"""Regression tests for the incremental Lean live session (actual Lean binaries).

Every check compares the incremental session against the unmodified
`replayFastState` on the whole event set, including tagged insertion
identities, not only the visible text.
"""
import random
import sys
import threading
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import live_server  # noqa: E402
from live_server import Room  # noqa: E402
from live_engine import merge  # noqa: E402
from live_session import LiveSession, SessionError, SessionRejected  # noqa: E402

TOK = lambda i: f'{i:032x}'


def head_tagged(room):
    """Tagged document of the head, from the session's cached state."""
    s = room.session
    with s.lock:
        s._ensure(room.head, room.lineage)
        ans = s._call({'op': 'extend', 'from': room.head, 'to': 10**9, 'tagged': True, 'events': []})
        s._call({'op': 'drop', 'keys': [10**9]})
    return ans['tagged'], ans['text']


def check_head(tc, room, legacy=False):
    events = list(room.versions[room.head].events)
    tagged, text = head_tagged(room)
    ref = room.session.full(events)
    tc.assertEqual(tagged, ref['tagged'])
    tc.assertEqual(text, ref['text'])
    tc.assertEqual(room.versions[room.head].text, ref['text'])
    if legacy:  # the original spawn-per-merge executable
        tc.assertEqual(merge(events), ref['text'])


def check_versions(tc, room):
    """Incrementally maintained frontier/count equal the full recomputation."""
    for number, v in room.versions.items():
        events = v.events
        tc.assertEqual(v.frontier, live_server.frontier(events), number)
        tc.assertEqual(v.count, len(events), number)
        tc.assertEqual(len({live_server.key(e) for e in events}), len(events), number)


def random_edit(rnd, text):
    n = len(text)
    r = rnd.random()
    if n and r < 0.25:
        start = rnd.randrange(n); count = min(n - start, rnd.randint(1, 4))
        return {'start': start, 'delete': count, 'insert': ''}
    start = rnd.randint(0, n)
    return {'start': start, 'delete': 0, 'insert': ''.join(rnd.choice('abcxyz ') for _ in range(rnd.randint(1, 5)))}


class SessionTests(unittest.TestCase):
    def setUp(self):
        self.session = LiveSession()
        self.room = Room(initial='Hello world', session=self.session)

    def tearDown(self):
        self.session.close()

    def simulate(self, users, rounds, seed, offline_every=0):
        rnd = random.Random(seed)
        room = self.room
        views = {}
        for u in range(users):
            s = room.state(TOK(u + 1))
            views[u] = (s['version'], s['text'])
        req = 0
        for step in range(rounds):
            u = rnd.randrange(users)
            base, text = views[u]
            op = random_edit(rnd, text)
            if len(text) + len(op['insert']) > 400:
                op = {'start': 0, 'delete': min(len(text), 30), 'insert': ''}
            req += 1
            r = room.edit(TOK(u + 1), base, [op], f'{req:032x}')
            # Offline users keep editing their own branch; online users adopt the head.
            offline = offline_every and (u % 2 == 0) and (step // offline_every) % 2 == 0
            views[u] = (r['branch_version'], r['branch_text']) if offline else (r['version'], r['text'])
            if step % 7 == 0:
                check_head(self, room, legacy=(step % 21 == 0))
        check_head(self, room, legacy=True)
        check_versions(self, room)
        return room

    def test_two_users_concurrent_typing(self):
        self.simulate(2, 120, 1)

    def test_five_users(self):
        self.simulate(5, 150, 2)

    def test_ten_users_offline_and_reconnect(self):
        self.simulate(10, 200, 3, offline_every=25)

    def test_large_deletion_concurrent_with_typing(self):
        room = self.room
        a, b = TOK(1), TOK(2)
        r = room.edit(a, 0, [{'start': 11, 'delete': 0, 'insert': 'x' * 300}], '1' * 32)
        v = r['version']
        big = room.edit(a, v, [{'start': 0, 'delete': 311, 'insert': 'gone'}], '2' * 32)
        typed = room.edit(b, v, [{'start': 150, 'delete': 0, 'insert': 'kept'}], '3' * 32)
        self.assertEqual(big['text'], 'gone')
        self.assertEqual(typed['branch_text'], 'Hello world' + 'x' * 139 + 'kept' + 'x' * 161)
        self.assertEqual(typed['text'], 'gonekept')
        check_head(self, room, legacy=True)

    def test_duplicate_request_and_fresh_retry_response(self):
        room = self.room
        a, b = TOK(1), TOK(2)
        ops = [{'start': 0, 'delete': 0, 'insert': 'A'}]
        first = room.edit(a, 0, ops, 'a' * 32)
        room.edit(b, first['version'], [{'start': 0, 'delete': 0, 'insert': 'B'}], 'b' * 32)
        again = room.edit(a, 0, ops, 'a' * 32)
        self.assertTrue(again['retried'])
        self.assertEqual(again['branch_version'], first['branch_version'])
        self.assertEqual(again['text'], 'BAHello world')   # current head, not the stale one
        self.assertEqual(again['version'], room.head)
        self.assertEqual(again['event_count'], first['event_count'] + 1)  # applied once
        with self.assertRaises(ValueError):
            room.edit(a, 0, [{'start': 0, 'delete': 0, 'insert': 'Z'}], 'a' * 32)

    def test_eviction_and_rebuild_from_old_base(self):
        session = LiveSession(capacity=2)
        room = Room(initial='abc', session=session)
        try:
            a, b = TOK(1), TOK(2)
            r = room.edit(a, 0, [{'start': 3, 'delete': 0, 'insert': 'd'}], '1' * 32)
            for i in range(10):
                r = room.edit(a, r['version'], [{'start': 0, 'delete': 0, 'insert': str(i)}], f'{i + 2:032x}')
            old = room.edit(b, 0, [{'start': 1, 'delete': 1, 'insert': 'B'}], 'f' * 32)  # base 0 was evicted
            self.assertEqual(old['branch_text'], 'aBc')
            self.assertGreater(session.stats['rebuilds'], 0)
            check_head(self, room, legacy=True)
        finally:
            session.close()

    def test_timeout_commits_nothing_and_recovers(self):
        room = self.room
        r = room.edit(TOK(1), 0, [{'start': 0, 'delete': 0, 'insert': 'Q'}], '1' * 32)
        head, count = room.head, len(room.versions)
        self.session.timeout = 1e-6
        with self.assertRaises(SessionError):
            room.edit(TOK(2), 0, [{'start': 0, 'delete': 0, 'insert': 'Z' * 50}], '2' * 32)
        self.assertEqual((room.head, len(room.versions)), (head, count))
        self.session.timeout = 10
        # The process restarted: states are rebuilt in Lean from the lineage.
        r2 = room.edit(TOK(2), 0, [{'start': 0, 'delete': 0, 'insert': 'Z'}], '3' * 32)
        self.assertEqual(sorted(r2['text']), sorted('ZQHello world'))  # order chosen by Lean; checked below
        check_head(self, room)

    def test_rejects_invalid_position_without_commit(self):
        head = self.room.head
        with self.assertRaises(ValueError):
            self.room.edit(TOK(1), 0, [{'start': 99, 'delete': 0, 'insert': 'X'}], '1' * 32)
        self.assertEqual(self.room.head, head)

    def test_lean_rejects_missing_parent_and_duplicates(self):
        s = self.session
        ev = lambda r, q, ps: {'id': {'replica': r, 'seq': q}, 'parents': [{'replica': a, 'seq': b} for a, b in ps],
                               'type': 'insert', 'position': 0, 'value': 'x'}
        lineage = lambda v: (None, ())
        s.extend(None, 500, (ev(1, 0, []),), lineage)
        with self.assertRaises(SessionRejected):
            s.extend(500, 501, (ev(1, 2, [(1, 1)]),), lineage)
        with self.assertRaises(SessionRejected):
            s.extend(500, 502, (ev(1, 0, []),), lineage)

    def test_state_polls_not_blocked_by_merge(self):
        room = self.room
        real = room.session.extend
        def slow(*a, **k):
            time.sleep(1.0)
            return real(*a, **k)
        room.session.extend = slow
        t = threading.Thread(target=room.edit, args=(TOK(1), 0, [{'start': 0, 'delete': 0, 'insert': 'S'}], '1' * 32))
        with live_server.LOCK:
            pass
        t.start(); time.sleep(0.2)
        started = time.perf_counter()
        with live_server.LOCK:  # as the HTTP handler does for /live-api/state
            room.state(TOK(2))
        self.assertLess(time.perf_counter() - started, 0.2)
        t.join()
        room.session.extend = real
        self.assertEqual(room.versions[room.head].text, 'SHello world')


if __name__ == '__main__':
    unittest.main()


class LongHistoryTests(unittest.TestCase):
    """Long histories, anchor checkpoints, eviction and offline reconnection."""

    def setUp(self):
        self.old_anchor, live_server.ANCHOR_EVENTS = live_server.ANCHOR_EVENTS, 25
        self.session = LiveSession(capacity=4)
        self.room = Room(initial='Start', session=self.session)

    def tearDown(self):
        live_server.ANCHOR_EVENTS = self.old_anchor
        self.session.close()

    def test_long_history_offline_replicas_after_several_anchors(self):
        room, rnd, req = self.room, random.Random(11), 0
        early = {}
        views = {u: (0, 'Start') for u in range(4)}
        while room.versions[room.head].count < 600:
            u = rnd.randrange(4)
            base, text = views[u]
            op = random_edit(rnd, text) if len(text) < 300 else {'start': 0, 'delete': 40, 'insert': ''}
            req += 1
            r = room.edit(TOK(u + 1), base, [op], f'{req:032x}')
            views[u] = (r['version'], r['text'])
            n = room.versions[room.head].count
            if n > 100 * (len(early) + 1):
                early[n] = (room.head, room.versions[room.head].text)
        self.assertGreaterEqual(len(room.anchors), 10)
        self.assertLessEqual(len(self.session.loaded), max(4, len(room.anchors) + 2))
        # Offline replicas whose bases precede several anchors reconnect:
        # concurrent edits after the anchors, then rebuilt from checkpoints.
        for i, (n, (base, text)) in enumerate(sorted(early.items())):
            req += 1
            r = room.edit(TOK(10 + i), base, [{'start': len(text) // 2, 'delete': min(3, len(text) // 2), 'insert': 'OFF'}], f'{req:032x}')
            self.assertIn('OFF', r['branch_text'])
            check_head(self, room)
        check_head(self, room, legacy=True)
        check_versions(self, room)

    def test_cold_restart_rebuilds_identical_tagged_state(self):
        room = self.room
        r = {'version': 0, 'text': 'Start'}
        for i in range(120):
            op = {'start': i % (len(r['text']) + 1), 'delete': 0 if i % 3 else min(2, len(r['text'])), 'insert': 'xy'}
            r = room.edit(TOK(1 + i % 3), r['version'], [op], f'{i + 1:032x}')
        before = head_tagged(room)
        self.session.close()  # lose every cached state
        self.assertEqual(head_tagged(room), before)
        check_head(self, room)
