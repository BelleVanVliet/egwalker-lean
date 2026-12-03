"""Run CANVAS_TEST_LEAN=1 for actual Lean adapter tests."""
import os
import unittest
from canvas_live import CanvasRoom, engine


def test_engine(events):
    # Explicit test double; never used by the running canvas server.
    from egwalker import Event, replay
    def ident(d): return (str(d['replica']), d['seq'])
    log = {ident(e['id']): Event(ident(e['id']), tuple(ident(p) for p in e['parents']), e['type'], e['position'], e.get('value', '')) for e in events}
    recs = replay(log, with_trace=False)['records']
    return [tuple(map(int, r['id'].split(':'))) for r in recs if r['visible']]


def add(n):
    return {'type':'add','stroke':{'id':f'{n:032x}','color':'#5752bf','width':3,'points':[[.1,.1],[.2,.2]]}}


def erase(n):
    return {'type':'erase','id':f'{n:032x}'}


def ids(s):
    return {x['id'] for x in s['strokes']}


class CanvasTests(unittest.TestCase):
    def setUp(self):
        self.r = CanvasRoom(engine if os.getenv('CANVAS_TEST_LEAN')=='1' else test_engine)
        self.a,self.b='a'*32,'b'*32
        self.r.state(self.a);self.r.state(self.b)

    def edit(self,who,base,ops,n):
        return self.r.edit(who,base,ops,f'{n:032x}')

    def test_concurrent_adds(self):
        a=self.edit(self.a,0,[add(1)],1)
        b=self.edit(self.b,0,[add(2)],2)
        self.assertEqual(ids(b),{f'{n:032x}' for n in (1,2)})
        self.assertEqual(self.r.state(self.a)['strokes'],b['strokes'])
        self.assertEqual(len(b['branch_strokes']),1)
        self.assertEqual(self.r.merge(tuple(reversed(self.r.versions[self.r.head].events))), list(self.r.versions[self.r.head].order))

    def test_concurrent_erase(self):
        base=self.edit(self.a,0,[add(1),add(2)],1)['version']
        self.edit(self.a,base,[erase(1)],2)
        b=self.edit(self.b,base,[erase(1)],3)
        self.assertEqual(ids(b),{f'{2:032x}'})
        self.assertEqual(b['event_count'],4)

    def test_concurrent_add_erase_and_branch_followup(self):
        base=self.edit(self.a,0,[add(1)],1)['version']
        self.edit(self.a,base,[add(2)],2)
        b=self.edit(self.b,base,[erase(1),add(3)],3)
        c=self.edit(self.b,b['branch_version'],[add(4)],4)
        self.assertEqual(ids(c),{f'{n:032x}' for n in (2,3,4)})
        self.assertEqual(c['event_count'],5)

    def test_duplicate_retry_and_invalid(self):
        a=self.edit(self.a,0,[add(1)],1)
        self.assertEqual(self.edit(self.a,0,[add(1)],1),a)
        with self.assertRaises(ValueError): self.edit(self.a,0,[add(2)],1)
        with self.assertRaises(ValueError): self.edit(self.a,a['version'],[erase(99)],2)
        with self.assertRaises(ValueError): self.edit(self.a,a['version'],[add(1)],3)
        self.assertEqual(self.r.state(self.a)['event_count'],1)

    def test_replay_snapshot(self):
        base=self.edit(self.a,0,[add(1)],1)['version']
        self.edit(self.a,base,[add(2)],2)
        self.edit(self.b,base,[erase(1)],3)
        h=self.r.history()
        d=self.r.replay_step(h['epoch'],h['version'],3)
        self.assertEqual([s['id'] for s in d['prepare_before']],[f'{1:032x}'])
        self.assertEqual(d['prepare_after'],[])
        self.assertEqual([s['id'] for s in d['effect']],[f'{2:032x}'])
        self.assertEqual(self.r.replay_step(h['epoch'],h['version'],0)['effect'],[])
        self.edit(self.a,h['version'],[add(4)],4)
        self.assertEqual(self.r.replay_step(h['epoch'],h['version'],3),d)

    def test_bad_payload_atomic(self):
        bad=add(2);bad['stroke']['points']=[[float('nan'),0]]
        with self.assertRaises(ValueError): self.edit(self.a,0,[add(1),bad],1)
        self.assertEqual(self.r.state(self.a)['strokes'],[])
        self.assertEqual(self.r.payloads,{})
        self.assertEqual(self.r.clients[self.a]['seq'],0)

if __name__=='__main__':unittest.main()
