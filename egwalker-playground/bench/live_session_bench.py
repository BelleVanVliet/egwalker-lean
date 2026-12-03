"""Live-document edit latency: original (full replay per edit) vs incremental session.
Usage: python3 bench/live_session_bench.py [--legacy-max N]   (needs the Lean binaries)
Measures one concurrent edit (stale base: branch + union replay) at each history size,
and sustained multi-user sessions. Numbers are wall-clock on the machine it runs on."""
import random, statistics, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import live_server
from live_server import Room
from live_engine import merge
from live_session import LiveSession

live_server.MAX_EVENTS = 10**6
live_server.MAX_TEXT = 10**6
live_server.valid_text = lambda v: isinstance(v, str) and '\r' not in v
TOK = lambda i: f'{i:032x}'
legacy_max = int(sys.argv[sys.argv.index('--legacy-max') + 1]) if '--legacy-max' in sys.argv else 1000


def grow(room, target, users, rnd, req):
    views = {u: (room.head, room.versions[room.head].text) for u in range(users)}
    while len(room.versions[room.head].events) < target:
        u = rnd.randrange(users)
        base, text = views[u]
        if text and rnd.random() < 0.2:
            s = rnd.randrange(len(text)); op = {'start': s, 'delete': min(3, len(text) - s), 'insert': ''}
        else:
            op = {'start': rnd.randint(0, len(text)), 'delete': 0, 'insert': ''.join(rnd.choice('abcde ') for _ in range(rnd.randint(1, 8)))}
        req[0] += 1
        t = time.perf_counter()
        r = room.edit(TOK(u + 1), base, [op], f'{req[0]:032x}')
        yield (time.perf_counter() - t) * 1000
        views[u] = (r['version'], r['text']) if rnd.random() < 0.7 else (r['branch_version'], r['branch_text'])


def concurrent_edit(room, req):
    base = max(0, room.head - 6)
    req[0] += 1
    t = time.perf_counter()
    room.edit(TOK(99), base, [{'start': 0, 'delete': 0, 'insert': 'hello'}], f'{req[0]:032x}')
    return (time.perf_counter() - t) * 1000


print('== single concurrent 5-char edit (branch + union) vs history size ==')
print('events  original_ms  incremental_ms')
session = LiveSession(timeout=120)
room = Room(initial='Welcome to Eg-walker!', session=session)
rnd = random.Random(7); req = [0]
for n in (100, 200, 400, 800, 1000, 2000):
    for _ in grow(room, n, 2, rnd, req):
        pass
    inc = concurrent_edit(room, req)
    orig = '-'
    if n <= legacy_max:
        legacy = Room(engine=merge)
        legacy.versions, legacy.head, legacy.next_version = dict(room.versions), room.head, room.next_version
        legacy.clients = room.clients
        try:
            orig = f'{concurrent_edit(legacy, req):.0f}'
        except Exception as e:
            orig = f'failed ({type(e).__name__})'
        room.versions, room.head, room.next_version = legacy.versions, legacy.head, legacy.next_version
        session.forget(list(session.loaded))  # head changed under the session: rebuild lazily
    print(f'{len(room.versions[room.head].events):6d}  {orig:>11}  {inc:14.1f}', flush=True)
session.close()

print('\n== sustained collaboration (incremental), edits until ~1000 events ==')
print('users  edits  p50_ms  p95_ms  max_ms')
for users in (2, 5, 10):
    session = LiveSession(timeout=120)
    room = Room(initial='Welcome to Eg-walker!', session=session)
    lat = list(grow(room, 1000, users, random.Random(users), [0]))
    q = statistics.quantiles(lat, n=20)
    print(f'{users:5d}  {len(lat):5d}  {statistics.median(lat):6.1f}  {q[18]:6.1f}  {max(lat):6.1f}', flush=True)
    session.close()
