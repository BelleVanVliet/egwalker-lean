"""Unverified transport and immutable stroke payloads; ordering is Lean's."""
import json
import math
import os
from pathlib import Path
import re
import secrets
import subprocess
import threading
import time
from dataclasses import dataclass
from collections import OrderedDict
from live_history import key, schedule, step_data
import diagnostics

BINARY = Path(os.environ.get('CANVAS_BINARY', Path(__file__).parent / 'canvas-engine/.lake/build/bin/canvas-merge')).expanduser().resolve()
TOKEN = re.compile(r'[a-f0-9]{32}\Z')
COLORS = {'#5752bf', '#e04444', '#ec6492', '#1689d6', '#15985b', '#efb319', '#20243a'}
MAX_EVENTS = 500
MAX_BODY = 180000
LOCK = threading.RLock()
SLOT = threading.BoundedSemaphore(1)
CACHE = OrderedDict()


def engine(events):
    if not events:
        return []
    if not BINARY.is_file():
        raise RuntimeError('Canvas engine missing: build canvas-engine with lake build.')
    try:
        p = subprocess.run([str(BINARY)], input=json.dumps({'events': list(events)})+'\n', text=True, capture_output=True, timeout=15)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError('Canvas merge timed out; your local strokes are retained.') from exc
    if p.returncode:
        raise RuntimeError('Canvas Lean process failed.')
    try:
        data = json.loads(p.stdout)
        if not data['ok']:
            raise RuntimeError(data.get('error', 'Lean rejected canvas history'))
        ids = [tuple(x) for x in data['order']]
        inserts = {key(e) for e in events if e['type'] == 'insert'}
        if len(ids) != len(set(ids)) or not set(ids) <= inserts:
            raise ValueError('Invalid tagged result')
        return ids
    except (ValueError, KeyError, TypeError) as exc:
        raise RuntimeError('Invalid canvas engine response') from exc


def is_token(t):
    return isinstance(t, str) and TOKEN.fullmatch(t) is not None


def eid(k):
    return {'replica': k[0], 'seq': k[1]}


def frontier(events):
    ids = {key(e) for e in events}
    for e in events:
        ids.difference_update((p['replica'], p['seq']) for p in e['parents'])
    return [eid(k) for k in sorted(ids)]


def stroke(value):
    if not isinstance(value, dict) or not is_token(value.get('id')):
        raise ValueError('Invalid stroke identity')
    color, width, points = value.get('color'), value.get('width'), value.get('points')
    if not isinstance(color, str) or color not in COLORS or type(width) is not int or not 1 <= width <= 20:
        raise ValueError('Invalid brush')
    if not isinstance(points, list) or not 1 <= len(points) <= 600:
        raise ValueError('Invalid stroke length')
    clean = []
    for p in points:
        if not isinstance(p, list) or len(p) != 2 or any(type(v) not in (int, float) or not 0 <= v <= 1 for v in p):
            raise ValueError('Invalid stroke coordinate')
        clean.append([round(v, 5) for v in p])
    return {'id': value['id'], 'color': color, 'width': width, 'points': clean}


@dataclass(frozen=True)
class Version:
    events: tuple
    order: tuple


class CanvasRoom:
    def __init__(self, merge=engine):
        self.merge = merge
        self.epoch = secrets.token_hex(16)
        self.versions = {0: Version((), ())}
        self.head = 0
        self.next_version = 1
        self.clients = {}
        self.payloads = {}
        self.stroke_ids = set()
        self.retries = {}

    def client(self, token):
        if not is_token(token):
            raise ValueError('Invalid browser identity')
        if token not in self.clients:
            if len(self.clients) >= 60:
                raise ValueError('Canvas visitor limit reached')
            self.clients[token] = {'id': len(self.clients)+1, 'seq': 0, 'seen': 0}
        c = self.clients[token]
        diagnostics.presence('canvas', c)
        c['seen'] = time.monotonic()
        return c

    def strokes(self, order):
        return [self.payloads[k] for k in order]

    def state(self, token):
        c = self.client(token)
        v = self.versions[self.head]
        active = [{'id': x['id'], 'name': f"Guest {x['id']}"} for x in self.clients.values() if time.monotonic()-x['seen'] < 8]
        return {'epoch': self.epoch, 'version': self.head, 'replica': c['id'], 'strokes': self.strokes(v.order), 'event_count': len(v.events), 'participants': active}

    def store(self, v):
        n = self.next_version
        self.next_version += 1
        self.versions[n] = v
        return n

    @diagnostics.track_edit('canvas')
    def edit(self, token, base, actions, request):
        c = self.client(token)
        if type(base) is not int or base not in self.versions or not is_token(request):
            raise ValueError('Unknown canvas version or request')
        if not isinstance(actions, list) or not 1 <= len(actions) <= 100:
            raise ValueError('Canvas batch must contain 1–100 actions')
        signature = json.dumps([base, actions], sort_keys=True)
        retry_key = (token, request)
        if retry_key in self.retries:
            old, response = self.retries[retry_key]
            if old != signature:
                raise ValueError('Request identity reused')
            return response
        original = self.versions[base]
        head = self.versions[self.head]
        order = list(original.order)
        additions, staged = [], {}
        new_ids = set()
        parents = frontier(original.events)
        seq = c['seq']

        def append(kind, pos):
            nonlocal seq, parents
            k = (c['id'], seq)
            seq += 1
            e = {'id': eid(k), 'parents': parents, 'type': kind, 'position': pos}
            if kind == 'insert':
                e['value'] = 'o'
            additions.append(e)
            parents = [e['id']]
            if len(head.events)+len(additions) > MAX_EVENTS:
                raise ValueError('Canvas history limit reached (500 events)')
            return k

        def payload(k):
            return staged[k] if k in staged else self.payloads[k]

        for action in actions:
            if not isinstance(action, dict):
                raise ValueError('Invalid canvas action')
            if action.get('type') == 'add':
                s = stroke(action.get('stroke'))
                if s['id'] in self.stroke_ids or s['id'] in new_ids:
                    raise ValueError('Stroke identity reused')
                k = append('insert', len(order))
                staged[k] = s
                new_ids.add(s['id'])
                order.append(k)
            elif action.get('type') == 'erase':
                target = action.get('id')
                if not is_token(target):
                    raise ValueError('Invalid eraser target')
                i = next((i for i,k in enumerate(order) if payload(k)['id']==target), None)
                if i is None:
                    raise ValueError('Stroke not visible in your causal version')
                append('delete', i)
                order.pop(i)
            else:
                raise ValueError('Unknown canvas action')
        branch_events = original.events + tuple(additions)
        actual_branch = tuple(diagnostics.replay(self.merge, branch_events, 'branch'))
        if actual_branch != tuple(order):
            raise RuntimeError('Lean local replay disagrees with stroke actions')
        branch = Version(branch_events, actual_branch)
        if base == self.head:
            merged = branch
        else:
            union = head.events + tuple(additions)
            merged = Version(union, tuple(diagnostics.replay(self.merge, union, 'union')))
        if not set(merged.order) <= (set(self.payloads) | set(staged)):
            raise RuntimeError('Unknown stroke returned by Lean')
        self.payloads.update(staged)
        self.stroke_ids.update(new_ids)
        c['seq'] = seq
        if base == self.head:
            self.head = self.store(merged)
            branch_id = self.head
        else:
            branch_id = self.store(branch)
            self.head = self.store(merged)
        response = {**self.state(token), 'branch_version': branch_id, 'branch_strokes': self.strokes(branch.order)}
        self.retries[retry_key] = (signature, response)
        return response

    def history(self):
        return {'epoch': self.epoch, 'version': self.head, 'events': schedule(self.versions[self.head].events)}

    def replay_step(self, epoch, version, step):
        if epoch != self.epoch or type(version) is not int or version not in self.versions:
            raise ValueError('Canvas snapshot expired')
        events = schedule(self.versions[version].events)
        if type(step) is not int or not 0 <= step <= len(events):
            raise ValueError('Invalid canvas replay step')
        # Same causal-subset reconstruction as text history, with strokes
        # rendered in the order returned by Lean's tagged output.
        def render(es):
            return self.strokes(self.merge(es))
        d = step_data(events, step, render)
        for field in ('prepare_before', 'prepare_after', 'effect'):
            if d[field] == '':
                d[field] = []
        return d


ROOM = CanvasRoom()


def dispatch(handler):
    try:
        if handler.headers.get_content_type() != 'application/json':
            raise ValueError('Expected JSON')
        size = int(handler.headers.get('Content-Length', '0'))
        if not 0 < size <= MAX_BODY:
            raise ValueError('Invalid request size')
        data = json.loads(handler.rfile.read(size))
        if not isinstance(data, dict):
            raise ValueError('Expected JSON object')
        path = handler.path
        token = data.get('client')
        if path == '/canvas-api/history-step':
            with LOCK:
                version, step, epoch = data.get('version'), data.get('step'), data.get('epoch')
                if epoch != ROOM.epoch or type(version) is not int or version not in ROOM.versions or type(step) is not int or not 0 <= step <= len(ROOM.versions[version].events):
                    raise ValueError('Invalid canvas snapshot')
                k = (epoch, version, step)
                if k in CACHE:
                    return handler.respond(200, CACHE[k])
            if not SLOT.acquire(blocking=False):
                return handler.respond(429, {'error': 'Canvas replay busy; retry.'})
            try:
                result = ROOM.replay_step(epoch, version, step)
                with LOCK:
                    CACHE[k] = result
                    if len(CACHE) > 24:
                        CACHE.popitem(last=False)
                return handler.respond(200, result)
            finally:
                SLOT.release()
        with LOCK:
            if path == '/canvas-api/state':
                result = ROOM.state(token)
            elif path == '/canvas-api/edit':
                if data.get('epoch') != ROOM.epoch:
                    raise ValueError('Canvas server restarted. Local strokes have not been submitted.')
                result = ROOM.edit(token, data.get('base'), data.get('actions'), data.get('request'))
            elif path == '/canvas-api/offline':
                c = ROOM.client(token)
                c['seen'] = 0
                diagnostics.offline('canvas', c)
                result = {'ok': True}
            elif path == '/canvas-api/history':
                result = ROOM.history()
            else:
                return handler.respond(404, {'error': 'Unknown canvas endpoint'})
        return handler.respond(200, result)
    except (ValueError, TypeError, KeyError) as exc:
        return handler.respond(400, {'error': str(exc)})
    except (RuntimeError, OSError) as exc:
        return handler.respond(503, {'error': str(exc)})
