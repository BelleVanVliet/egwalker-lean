"""Long-history live-document benchmark (actual Lean session).
Usage: python3 bench/history_bench.py 1000 2000 3000
For each size: grow a 3-user document, then measure an ordinary edit, a
concurrent edit, an offline replica reconnecting from the version at half the
history (with and without anchor checkpoints), a cold rebuild of the head after
a Lean restart, Lean RSS and cached states."""
import random, subprocess, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import live_server
from live_server import Room
from live_session import LiveSession

live_server.MAX_EVENTS = 10**6
TOK = lambda i: f'{i:032x}'
ms = lambda t: f'{(time.perf_counter() - t) * 1000:8.0f}'
rss = lambda p: int(subprocess.check_output(['ps', '-o', 'rss=', '-p', str(p.pid)])) // 1024


def edit(room, u, base, text, rnd, req):
    if len(text) > 400 or (text and rnd.random() < 0.3):
        st = rnd.randrange(len(text)); op = {'start': st, 'delete': min(len(text) - st, rnd.randint(1, 6)), 'insert': ''}
    else:
        op = {'start': rnd.randint(0, len(text)), 'delete': 0, 'insert': ''.join(rnd.choice('abc ') for _ in range(rnd.randint(1, 6)))}
    req[0] += 1
    return room.edit(TOK(u), base, [op], f'{req[0]:032x}')


print('events  edit_ms  concurrent_ms  offline_anchor_ms  offline_noanchor_ms  cold_rebuild_ms  lean_rss_mb  cached  anchors  tombstones')
for target in map(int, sys.argv[1:] or ['1000', '2000']):
    session = LiveSession(timeout=600)
    room = Room(initial='Welcome to Eg-walker!', session=session)
    rnd, req, mid = random.Random(target), [0], None
    views = {u: (0, room.versions[0].text) for u in (1, 2, 3)}
    while room.versions[room.head].count < target:
        u = rnd.randint(1, 3)
        r = edit(room, u, *views[u], rnd, req)
        views[u] = (r['version'], r['text'])
        if mid is None and room.versions[room.head].count >= target // 2:
            mid = room.head
    n = room.versions[room.head].count
    t = time.perf_counter(); edit(room, 1, room.head, room.versions[room.head].text, rnd, req); e_ms = ms(t)
    t = time.perf_counter(); edit(room, 2, room.head - 3, room.versions[room.head - 3].text, rnd, req); c_ms = ms(t)
    session.forget([v for v in list(session.loaded) if v != room.head and v not in room.anchors])
    t = time.perf_counter(); edit(room, 4, mid, room.versions[mid].text, rnd, req); oa_ms = ms(t)
    session.forget([v for v in list(session.loaded) if v != room.head])
    anchors, room.anchors = room.anchors, set()
    t = time.perf_counter(); edit(room, 5, mid, room.versions[mid].text, rnd, req); on_ms = ms(t)
    room.anchors = anchors
    tomb = sum(1 for e in room.versions[room.head].events if e['type'] == 'insert') - len(room.versions[room.head].text)
    mem, cached = rss(session.proc), len(session.loaded)
    session.close()  # cold: new process, rebuild head from lineage
    t = time.perf_counter(); session.extend(room.head, 10**9, (), room.lineage); cold = ms(t)
    print(f'{n:6d} {e_ms} {c_ms:>14} {oa_ms:>18} {on_ms:>20} {cold:>16} {mem:12d} {cached:7d} {len(anchors):8d} {tomb:11d}', flush=True)
    session.close()
