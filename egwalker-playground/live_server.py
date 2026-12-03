"""One shared live text document + a private educational sandbox per browser.
Networking, UI and event translation are not formally verified.
"""
from dataclasses import dataclass
from http.cookies import SimpleCookie
from http.server import ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import secrets
import threading
import time
from urllib.parse import urlsplit

import server as sandbox
import canvas_live
from live_engine import merge
from live_history import schedule, step_data
from collections import OrderedDict

ROOT = Path(__file__).resolve().parent / 'static'
MAX_TEXT = 500
MAX_EVENTS = 1000
MAX_CLIENTS = 60
MAX_BODY = 48000
TOKEN = re.compile(r'[a-f0-9]{32}\Z')
LOCK = threading.RLock()
SANDBOXES = {}
HISTORY_SLOTS = threading.BoundedSemaphore(1)
HISTORY_CACHE = OrderedDict()


def valid_text(value):
    return isinstance(value, str) and len(value) <= MAX_TEXT and not any(0xD800 <= ord(c) <= 0xDFFF or c == '\r' for c in value)


def key(event):
    return (event['id']['replica'], event['id']['seq'])


def event_id(pair):
    return {'replica': pair[0], 'seq': pair[1]}


def frontier(events):
    ids = {key(e) for e in events}
    for e in events:
        ids.difference_update((p['replica'], p['seq']) for p in e['parents'])
    return sorted(ids)


@dataclass(frozen=True)
class Version:
    events: tuple
    text: str


class Room:
    def __init__(self, engine=merge, initial=''):
        self.engine = engine
        self.epoch = secrets.token_hex(16)
        self.versions = {0: Version((), '')}
        self.head = 0
        self.next_version = 1
        self.clients = {}
        self.retries = {}
        if initial:
            if not valid_text(initial):
                raise ValueError('Invalid initial document')
            events = []
            for i, c in enumerate(initial):
                events.append({'id': event_id((0, i)), 'parents': [event_id((0, i - 1))] if i else [], 'type': 'insert', 'position': i, 'value': c})
            actual = engine(events)
            if actual != initial:
                raise RuntimeError('Unexpected initial Lean replay')
            self.versions[0] = Version(tuple(events), actual)

    def client(self, token):
        if not isinstance(token, str) or not TOKEN.fullmatch(token):
            raise ValueError('Invalid browser identity')
        if token not in self.clients:
            if len(self.clients) >= MAX_CLIENTS:
                raise ValueError('Demo visitor limit reached; restart the local server to clear it.')
            self.clients[token] = {'id': len(self.clients) + 1, 'seq': 0, 'seen': 0}
        c = self.clients[token]
        c['seen'] = time.monotonic()
        return c

    def state(self, token):
        c = self.client(token)
        v = self.versions[self.head]
        active = [{'id': x['id'], 'name': f"Guest {x['id']}"} for x in self.clients.values() if time.monotonic() - x['seen'] < 8]
        return {'epoch': self.epoch, 'version': self.head, 'text': v.text, 'event_count': len(v.events), 'replica': c['id'], 'participants': active, 'max_text': MAX_TEXT, 'max_events': MAX_EVENTS}

    def history(self):
        return {'epoch': self.epoch, 'version': self.head, 'events': schedule(self.versions[self.head].events)}

    def offline(self, token):
        self.client(token)['seen'] = 0
        return {'ok': True}

    def store(self, v):
        n = self.next_version
        self.next_version += 1
        self.versions[n] = v
        return n

    def edit(self, token, base, operations, request):
        c = self.client(token)
        if not isinstance(request, str) or not TOKEN.fullmatch(request):
            raise ValueError('Invalid request identity')
        if type(base) is not int or base not in self.versions:
            raise ValueError('Unknown document version; keep a copy of your draft and reload.')
        if not isinstance(operations, list) or not 1 <= len(operations) <= MAX_EVENTS:
            raise ValueError('Invalid edit batch')
        retry_key = (token, request)
        signature = json.dumps([base, operations], sort_keys=True)
        if retry_key in self.retries:
            old_signature, result = self.retries[retry_key]
            if old_signature != signature:
                raise ValueError('Request identity was reused for another edit')
            return result
        original = self.versions[base]
        text = original.text
        branch_events = list(original.events)
        additions = []
        parents = [event_id(p) for p in frontier(branch_events)]
        seq = c['seq']

        def append(kind, pos, char=None):
            nonlocal seq, parents
            eid = event_id((c['id'], seq))
            seq += 1
            ev = {'id': eid, 'parents': parents, 'type': kind, 'position': pos}
            if char is not None:
                ev['value'] = char
            additions.append(ev)
            parents = [eid]
            if len(self.versions[self.head].events) + len(additions) > MAX_EVENTS:
                raise ValueError(f'Demo history limit ({MAX_EVENTS} events) reached. Copy your draft before reloading.')

        for op in operations:
            if not isinstance(op, dict):
                raise ValueError('Invalid operation')
            start, count, insert = op.get('start'), op.get('delete'), op.get('insert')
            if type(start) is not int or type(count) is not int or start < 0 or count < 0 or start + count > len(text) or not valid_text(insert):
                raise ValueError('Edit position does not match its original version')
            target = text[:start] + insert + text[start + count:]
            if not valid_text(target):
                raise ValueError(f'Document limit is {MAX_TEXT} characters')
            for _ in range(count):
                append('delete', start)
            for i, char in enumerate(insert):
                append('insert', start + i, char)
            text = target

        # Every accepted branch and union is replayed by Lean. Nothing is
        # committed until both succeed. Never compute a merge in Python.
        branch = Version(tuple(branch_events + additions), text)
        head = self.versions[self.head]
        if additions:
            if self.engine(branch.events) != text:
                raise RuntimeError('Lean local replay disagreed with the edit; nothing committed.')
            if base == self.head:
                merged = branch
            else:
                union = tuple(head.events) + tuple(additions)
                result = self.engine(union)
                if not valid_text(result):
                    raise ValueError('Merged document exceeds the demo limit')
                merged = Version(union, result)
            if base == self.head:
                self.head = self.store(merged)
                branch_id = self.head
            else:
                branch_id = self.store(branch)
                self.head = self.store(merged)
            c['seq'] = seq
        else:
            branch_id = base
        result = {**self.state(token), 'branch_version': branch_id, 'branch_text': text}
        self.retries[retry_key] = (signature, result)
        # All successful nonempty edits are bounded by MAX_EVENTS; cap no-ops too.
        if len(self.retries) > 2500:
            self.retries.pop(next(iter(self.retries)))
        return result


ROOM = None


def room():
    global ROOM
    if ROOM is None:
        ROOM = Room(initial=os.environ.get('LIVE_INITIAL_TEXT', 'Welcome to Eg-walker!\n\nThis is a shared document. Try editing it together.'))
    return ROOM


class Handler(sandbox.Handler):
    def setup(self):
        super().setup()
        self.connection.settimeout(20)
        self.sandbox_cookie = None

    def end_headers(self):
        if self.sandbox_cookie:
            self.send_header('Set-Cookie', f'eg_sandbox={self.sandbox_cookie}; Path=/; SameSite=Lax; HttpOnly')
        super().end_headers()

    def serve_file(self, name):
        data = (ROOT / name).read_bytes()
        mime = {'.html': 'text/html', '.css': 'text/css', '.js': 'application/javascript'}[Path(name).suffix]
        self.send_response(200)
        self.send_header('Content-Type', mime + '; charset=utf-8')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(data)

    def sandbox_world(self):
        cookie = SimpleCookie()
        try:
            cookie.load(self.headers.get('Cookie', ''))
            token = cookie['eg_sandbox'].value if 'eg_sandbox' in cookie else ''
        except Exception:
            token = ''
        if token not in SANDBOXES:
            if len(SANDBOXES) >= 60:
                SANDBOXES.pop(next(iter(SANDBOXES)))
            token = secrets.token_hex(16)
            SANDBOXES[token] = sandbox.Playground()
            self.sandbox_cookie = token
        return SANDBOXES[token]

    def with_sandbox(self, method):
        # The old handler uses a global world. Hold its RLock for the whole
        # dispatch so another browser cannot accidentally access that world.
        with sandbox.LOCK:
            previous = sandbox.world
            sandbox.world = self.sandbox_world()
            try:
                return method()
            finally:
                sandbox.world = previous

    def do_GET(self):
        self.path = urlsplit(self.path).path
        if self.path in ('/', '/live', '/live.html'):
            return self.serve_file('live.html')
        if self.path in ('/live.css', '/live.js', '/history.js', '/history.css', '/canvas.js', '/canvas.css'):
            return self.serve_file(self.path[1:])
        if self.path == '/healthz':
            return self.respond(200, {'ok': True})
        if self.path == '/sandbox':
            self.path = '/index.html'
            return self.with_sandbox(super().do_GET)
        if self.path in ('/index.html', '/api/state'):
            return self.with_sandbox(super().do_GET)
        return super().do_GET()

    def history_step(self, data):
        with LOCK:
            r = room()
            version, step = data.get('version'), data.get('step')
            if data.get('epoch') != r.epoch or type(version) is not int or version not in r.versions:
                raise ValueError('History snapshot expired; refresh the history.')
            if type(step) is not int or not 0 <= step <= len(r.versions[version].events):
                raise ValueError('Invalid replay step')
            cache_key = (r.epoch, version, step)
            if cache_key in HISTORY_CACHE:
                HISTORY_CACHE.move_to_end(cache_key)
                return self.respond(200, HISTORY_CACHE[cache_key])
            events = r.versions[version].events
        # Snapshot is immutable. Expensive replay runs outside the editing lock.
        if not HISTORY_SLOTS.acquire(blocking=False):
            return self.respond(429, {'error': 'Replay busy; try again in a moment.'})
        try:
            result = step_data(schedule(events), step, r.engine)
            with LOCK:
                HISTORY_CACHE[cache_key] = result
                while len(HISTORY_CACHE) > 120:
                    HISTORY_CACHE.popitem(last=False)
            return self.respond(200, result)
        finally:
            HISTORY_SLOTS.release()

    def do_POST(self):
        self.path = urlsplit(self.path).path
        if self.path.startswith('/canvas-api/'):
            return canvas_live.dispatch(self)
        if not self.path.startswith('/live-api/'):
            return self.with_sandbox(super().do_POST)
        try:
            if self.headers.get_content_type() != 'application/json':
                raise ValueError('Expected application/json')
            size = int(self.headers.get('Content-Length', '0'))
            if not 0 < size <= MAX_BODY:
                raise ValueError('Invalid request size')
            data = json.loads(self.rfile.read(size))
            if not isinstance(data, dict):
                raise ValueError('Expected JSON object')
            token = data.get('client')
            if self.path == '/live-api/history-step':
                return self.history_step(data)
            with LOCK:
                if self.path == '/live-api/history':
                    response = room().history()
                elif self.path == '/live-api/state':
                    response = room().state(token)
                elif self.path == '/live-api/edit':
                    if data.get('epoch') != room().epoch:
                        raise ValueError('The server restarted. Your draft is still local; copy it before reloading.')
                    response = room().edit(token, data.get('base'), data.get('operations'), data.get('request'))
                elif self.path == '/live-api/offline':
                    response = room().offline(token)
                else:
                    return self.respond(404, {'error': 'Unknown endpoint'})
            return self.respond(200, response)
        except (ValueError, TypeError, KeyError) as exc:
            return self.respond(400, {'error': str(exc)})
        except (RuntimeError, OSError) as exc:
            return self.respond(503, {'error': str(exc)})


if __name__ == '__main__':
    host = os.environ.get('HOST', '127.0.0.1')
    port = int(os.environ.get('PORT', '8001'))
    print(f'Eg-walker Docs: http://{host}:{port}', flush=True)
    ThreadingHTTPServer((host, port), Handler).serve_forever()
