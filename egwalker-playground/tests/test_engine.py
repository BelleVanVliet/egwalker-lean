import unittest
from egwalker import Event, replay
from server import Playground

class Tests(unittest.TestCase):
    def test_sequential_edits(self):
        p=Playground();p.edit('A','hello');self.assertEqual(p.text('A'),'hello');p.edit('A','hllo');self.assertEqual(p.text('A'),'hllo');p.edit('A','hullo');self.assertEqual(p.text('A'),'hullo')
    def test_disconnected_merge(self):
        p=Playground();p.set_online('B',False);p.edit('A','cat');p.edit('B','dog');p.merge();self.assertEqual(p.text('A'),p.text('B'));self.assertEqual(len(p.text('A')),6)
    def test_rejoin_then_edit(self):
        p=Playground();p.edit('A','hi');p.merge();p.edit('B','hiya');p.merge();self.assertEqual(p.text('A'),'hiya')
    def test_concurrent_deletion(self):
        p=Playground();p.edit('A','abc');p.merge();p.edit('A','ac');p.edit('B','ac');p.merge();self.assertEqual(p.text('A'),'ac')
    def test_conflicting_insertions(self):
        p=Playground();p.edit('A','a');p.merge();p.edit('A','ax');p.edit('B','ay');p.merge();self.assertEqual(p.text('A'),p.text('B'))
    def test_event_order_determinism(self):
        a=Event(('A',1),(),'insert',0,'a');b=Event(('B',1),(),'insert',0,'b')
        self.assertEqual(replay({a.id:a,b.id:b})['text'],replay({b.id:b,a.id:a})['text'])
    def test_local_insert_at_front(self):
        p=Playground();p.edit('A','abc');p.edit('A','Xabc');self.assertEqual(p.text('A'),'Xabc')
    def test_local_middle_insert(self):
        p=Playground();p.edit('A','ab');p.edit('A','aXb');self.assertEqual(p.text('A'),'aXb')

if __name__=='__main__':unittest.main()
