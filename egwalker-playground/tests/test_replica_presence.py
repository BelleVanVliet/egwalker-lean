import unittest
from unittest.mock import patch
import replica_presence as p

class PresenceTests(unittest.TestCase):
    def test_refresh_and_slot_reuse(self):
        clients = {}
        with patch.object(p.time, 'monotonic', return_value=100):
            a = p.acquire(clients, 'a'); a.update(seen=100, seq=17)
            b = p.acquire(clients, 'b'); b['seen'] = 100
            self.assertIs(p.acquire(clients, 'a'), a)
            self.assertEqual(a['seq'],17)
            a['seen'] = 0
            c = p.acquire(clients, 'c'); c['seen'] = 100
            self.assertEqual((c['guest'], c['id']), (1,3))
            self.assertEqual(a['id'],1)
            self.assertEqual(a['seq'],17)
            self.assertEqual([x['id'] for x in p.participants(clients)], [3,2])
            self.assertIs(p.acquire(clients,'a'),a)
            a['seen']=100
            self.assertEqual((a['guest'],a['id'],a['seq']), (3,1,17))
    def test_expired_users_do_not_exhaust_active_limit(self):
        clients={}
        with patch.object(p.time, 'monotonic', return_value=100):
            for i in range(80):
                c=p.acquire(clients,str(i)); c['seen']=80
                self.assertEqual(c['id'],i+1)
                self.assertEqual(c['guest'],1)
            self.assertEqual(p.participants(clients),[])
    def test_active_limit(self):
        clients={}
        with patch.object(p.time, 'monotonic', return_value=100), patch.object(p,'ACTIVE_LIMIT',2):
            for k in ('a','b'):
                p.acquire(clients,k)['seen']=100
            with self.assertRaises(ValueError): p.acquire(clients,'c')
            self.assertEqual(len(clients),2)
            self.assertEqual(p.acquire(clients,'a')['id'],1)
