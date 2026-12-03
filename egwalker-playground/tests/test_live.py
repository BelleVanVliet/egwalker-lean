"""Transport tests. Run actual Lean tests with LIVE_TEST_LEAN=1."""
import os
import unittest
from live_server import Room, frontier
from live_engine import merge
from live_history import schedule, step_data


def test_engine(events):
    # Test double for checking network/version mechanics on systems without Lean.
    from egwalker import Event, replay
    def eid(value): return (str(value['replica']), value['seq'])
    log = {eid(e['id']): Event(eid(e['id']), tuple(eid(p) for p in e['parents']), e['type'], e['position'], e.get('value', '')) for e in events}
    return replay(log, with_trace=False)['text']


class LiveTests(unittest.TestCase):
    def setUp(self):
        lean = os.getenv('LIVE_TEST_LEAN') == '1'
        session = None
        if lean and os.getenv('LIVE_TEST_SESSION', '1') == '1':
            from live_session import LiveSession
            session = LiveSession()
        self.room = Room(engine=merge if lean else test_engine, initial='CAT', session=session)
        self.a, self.b = 'a'*32, 'b'*32
        self.room.state(self.a); self.room.state(self.b)

    def test_concurrent_insert_delete(self):
        a = self.room.edit(self.a, 0, [{'start':0,'delete':0,'insert':'S'}], '1'*32)
        self.assertEqual(a['text'], 'SCAT')
        b = self.room.edit(self.b, 0, [{'start':1,'delete':1,'insert':''}], '2'*32)
        self.assertEqual(b['text'], 'SCT')
        self.assertEqual(b['branch_text'], 'CT')
        self.assertEqual(self.room.state(self.a)['text'], 'SCT')

    def test_retry_and_followup(self):
        ops = [{'start':0,'delete':0,'insert':'S'}]
        a = self.room.edit(self.a, 0, ops, '1'*32)
        again = self.room.edit(self.a, 0, ops, '1'*32)
        self.assertEqual({k: v for k, v in again.items() if k != 'retried'}, a)
        b = self.room.edit(self.b, 0, [{'start':1,'delete':1,'insert':''}], '2'*32)
        c = self.room.edit(self.b, b['branch_version'], [{'start':2,'delete':0,'insert':'!'}], '3'*32)
        self.assertEqual(c['text'], 'SCT!')
        self.assertEqual(c['event_count'], 6)
        self.assertEqual(len(frontier(self.room.versions[self.room.head].events)), 2)

    def test_unicode_and_invalid_position(self):
        a = self.room.edit(self.a, 0, [{'start':3,'delete':0,'insert':'🙂'}], '1'*32)
        self.assertEqual(a['text'], 'CAT🙂')
        self.assertEqual(self.room.edit(self.a, a['version'], [{'start':3,'delete':1,'insert':''}], '2'*32)['text'], 'CAT')
        with self.assertRaises(ValueError): self.room.edit(self.a, a['version'], [{'start':99,'delete':0,'insert':'X'}], '3'*32)
        self.assertEqual(self.room.state(self.a)['text'], 'CAT')

    def test_simultaneous_deletion(self):
        op = [{'start':1,'delete':1,'insert':''}]
        self.room.edit(self.a, 0, op, '1'*32)
        result = self.room.edit(self.b, 0, op, '2'*32)
        self.assertEqual(result['text'], 'CT')

    def test_live_history_replay(self):
        self.room.edit(self.a, 0, [{'start':0,'delete':0,'insert':'S'}], '1'*32)
        self.room.edit(self.b, 0, [{'start':1,'delete':1,'insert':''}], '2'*32)
        h = self.room.history()
        self.assertEqual(len(h['events']), 5)
        self.assertEqual(schedule(list(reversed(h['events']))), h['events'])
        step = step_data(h['events'], 5, self.room.engine)
        self.assertEqual(step['prepare_before'], 'CAT')
        self.assertEqual(step['prepare_after'], 'CT')
        self.assertEqual(step['effect'], 'SCT')
        self.assertEqual(step['retreat'], ['1:0'])
        self.assertEqual(step['advance'], [])
        self.assertEqual(step_data(h['events'], 0, self.room.engine)['effect'], '')
        with self.assertRaises(ValueError): step_data(h['events'], 6, self.room.engine)
        self.room.edit(self.b, h['version'], [{'start':3,'delete':0,'insert':'!'}], '3'*32)
        self.assertEqual(step_data(h['events'], 5, self.room.engine)['effect'], 'SCT')
        self.assertNotEqual(self.room.history()['version'], h['version'])

    def test_epoch_unique(self):
        self.assertNotEqual(self.room.epoch, Room(engine=self.room.engine).epoch)
        self.assertEqual(self.room.state(self.a)['epoch'], self.room.history()['epoch'])

if __name__ == '__main__': unittest.main()
