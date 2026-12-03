import json
import threading
import unittest
from urllib.request import urlopen
from http.server import ThreadingHTTPServer
import diagnostics
import live_server
import canvas_live


class DiagnosticTests(unittest.TestCase):
    def test_snapshot_and_rejected_edit(self):
        def text_engine(events):
            text = ''
            for e in events:
                pos = e['position']
                if e['type'] == 'insert':
                    text = text[:pos] + e['value'] + text[pos:]
                else:
                    text = text[:pos] + text[pos+1:]
            return text
        text = live_server.Room(engine=text_engine)
        canvas = canvas_live.CanvasRoom(lambda es: [(e['id']['replica'],e['id']['seq']) for e in es if e['type']=='insert'])
        token = 'f'*32
        text.edit(token, 0, [{'start':0,'delete':0,'insert':'X'}], 'a'*32)
        with self.assertRaises(ValueError):
            text.edit(token, 0, [{'start':5,'delete':0,'insert':'REJECTED_CONTENT'}], 'b'*32)
        text.offline(token)
        canvas.edit(token, 0, [{'type':'add','stroke':{'id':'c'*32,'color':'#5752bf','width':3,'points':[[.1,.2]]}}], 'd'*32)
        raw = diagnostics.export(text, threading.RLock(), canvas, threading.RLock())
        data = json.loads(raw)
        self.assertEqual(data['text']['versions'][-1]['text'], 'X')
        self.assertEqual(data['canvas']['stroke_payloads'][0]['stroke']['points'], [[.1,.2]])
        self.assertNotIn(token.encode(), raw)
        self.assertNotIn(b'REJECTED_CONTENT', raw)
        self.assertTrue(any(r['action']=='edit' and not r['ok'] for r in data['journal']))
        self.assertTrue(any(r['action']=='edit' and r['replays'] for r in data['journal']))

    def test_button_only_on_diagnostic_page(self):
        server = ThreadingHTTPServer(('127.0.0.1',0), live_server.Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        base = f'http://127.0.0.1:{server.server_port}'
        try:
            with urlopen(base+'/') as r:
                self.assertNotIn(b'Download diagnostics', r.read())
            with urlopen(base+'/download-diagnostic') as r:
                self.assertIn(b'Download diagnostics', r.read())
            with urlopen(base+'/download-diagnostic.json') as r:
                self.assertIn('attachment', r.headers['Content-Disposition'])
                self.assertEqual(json.load(r)['format'], 'egwalker-diagnostics-v1')
        finally:
            server.shutdown()
            server.server_close()
            thread.join()
