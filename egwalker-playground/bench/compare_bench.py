"""Before/after live-document benchmark on identical, deterministic workloads.

Usage:
  python3 bench/compare_bench.py --root DIR --binary PATH --label NAME [--cap SECONDS] SIZES...

  --root    egwalker-playground directory whose Python server code is measured
  --binary  live-session executable (Lean) to use
  --cap     wall-clock budget per size for growing the history (default 900 s);
            larger sizes are skipped once a size exceeds it

Workloads (fixed seeds, so every configuration receives the same edits):
  typing  one user typing and deleting at the head (sequential history)
  multi   5 users; each edits its own view (30% deletions) and adopts the head
          with probability 0.7, else keeps its branch (concurrent history)
Then, at each size: one concurrent edit (stale base), an offline replica
reconnecting from the version at half the history, a new user's first edit,
a cold Lean restart rebuilding the head, and state-poll latency while a merge
runs. `tagged` is a hash of the head's tagged document (identity, character)
from the Lean session; equal hashes across configurations = same result.
Local wall-clock numbers; Render's CPU is slower and shared.
"""
import argparse, hashlib, json, os, random, statistics, subprocess, sys, threading, time

ap = argparse.ArgumentParser()
ap.add_argument('--root', required=True)
ap.add_argument('--binary', required=True)
ap.add_argument('--label', required=True)
ap.add_argument('--cap', type=float, default=900)
ap.add_argument('--workloads', default='typing,multi')
ap.add_argument('sizes', nargs='+', type=int)
args = ap.parse_args()
os.environ['LIVE_SESSION_BINARY'] = args.binary
sys.path.insert(0, os.path.abspath(args.root))
import live_server  # noqa: E402
from live_server import Room  # noqa: E402
from live_session import LiveSession  # noqa: E402

live_server.MAX_EVENTS = 10**7
TOK = lambda i: f'{i:032x}'
rss = lambda p: int(subprocess.check_output(['ps', '-o', 'rss=', '-p', str(p.pid)])) // 1024


def count(v):
    """Events in a version (older Version classes have no `count`)."""
    return v.count if hasattr(v, 'count') else len(v.events)


def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def op_for(rnd, text, typing):
    if text and (len(text) > 350 or rnd.random() < (0.15 if typing else 0.3)):
        s = rnd.randrange(len(text)) if not typing else max(0, len(text) - rnd.randint(1, 8))
        return {'start': s, 'delete': min(len(text) - s, rnd.randint(1, 5)), 'insert': ''}
    pos = len(text) if typing and rnd.random() < 0.8 else rnd.randint(0, len(text))
    return {'start': pos, 'delete': 0, 'insert': ''.join(rnd.choice('abcdefgh ') for _ in range(rnd.randint(1, 5)))}


def head_tagged(room):
    s = room.session
    with s.lock:
        s._ensure(room.head, room.lineage)
        ans = s._call({'op': 'extend', 'from': room.head, 'to': 10**9, 'tagged': True, 'events': []})
        s._call({'op': 'drop', 'keys': [10**9]})
        s.loaded.pop(10**9, None)
    return hashlib.sha256(json.dumps(ans['tagged']).encode()).hexdigest()[:12]


def timed(fn):
    t = time.perf_counter(); r = fn(); return (time.perf_counter() - t) * 1000, r


print(f'# {args.label}: root={args.root} binary={args.binary}', flush=True)
print('workload label        events  grow_s  edit_p50  edit_p95  edit_max  concurrent  offline_mid  new_user  cold_rebuild  poll_max_ms  lean_rss_mb  tagged', flush=True)
for workload in args.workloads.split(','):
    typing = workload == 'typing'
    users = 1 if typing else 5
    session = LiveSession(timeout=3600)
    room = Room(initial='Welcome to Eg-walker!', session=session)
    rnd, req = random.Random(42), [0]
    views = {u: (0, room.versions[0].text) for u in range(users)}
    lat, mid, start = [], None, time.perf_counter()

    def edit(u, base, text):
        req[0] += 1
        return room.edit(TOK(u + 1), base, [op_for(rnd, text, typing)], f'{req[0]:032x}')

    for size in sorted(args.sizes):
        lat.clear()
        mid = None
        capped = False
        t0 = time.perf_counter()
        while count(room.versions[room.head]) < size:
            if time.perf_counter() - t0 > args.cap:
                capped = True
                break
            u = rnd.randrange(users)
            base, text = views[u]
            if typing:
                base, text = room.head, room.versions[room.head].text
            ms, r = timed(lambda: edit(u, base, text))
            lat.append(ms)
            if typing or rnd.random() < 0.7:
                views[u] = (r['version'], r['text'])
            else:
                views[u] = (r['branch_version'], r['branch_text'])
            if mid is None and count(room.versions[room.head]) >= size // 2:
                mid = room.head
        n = count(room.versions[room.head])
        grow = time.perf_counter() - t0
        if capped:
            print(f'{workload:8s} {args.label:12s} {n:7d}  capped after {grow:.0f} s (budget {args.cap:.0f} s); larger sizes skipped', flush=True)
            break
        recent = lat[-100:]
        # concurrent edit from a base 6 versions behind the head
        base = max(0, room.head - 6)
        conc, _ = timed(lambda: edit(users + 1, base, room.versions[base].text))
        # offline replica reconnecting from the middle of this segment
        mid = mid if mid is not None else room.head
        off, _ = timed(lambda: edit(users + 2, mid, room.versions[mid].text))
        # new user: state + first edit at the head
        newu, _ = timed(lambda: (room.state(TOK(10**6 + n)), edit(users + 3, room.head, room.versions[room.head].text)))
        # polls while a concurrent merge runs
        polls, done = [], threading.Event()

        def poll():
            while not done.is_set():
                t = time.perf_counter()
                with live_server.LOCK:
                    room.state(TOK(2 * 10**6))
                polls.append((time.perf_counter() - t) * 1000)
                time.sleep(0.002)
        th = threading.Thread(target=poll); th.start()
        base = max(0, room.head - 10)
        edit(users + 4, base, room.versions[base].text)
        done.set(); th.join()
        mem = rss(session.proc)
        tag = head_tagged(room)
        session.close()  # cold: a new Lean process rebuilds the head from lineage
        cold, _ = timed(lambda: session.extend(room.head, 10**9 + 1, (), room.lineage))
        session.forget([10**9 + 1])
        print(f'{workload:8s} {args.label:12s} {count(room.versions[room.head]):7d} {grow:7.1f} {statistics.median(recent):9.1f} {pct(recent, .95):9.1f} {max(recent):9.1f}'
              f' {conc:11.1f} {off:12.1f} {newu:9.1f} {cold:13.0f} {max(polls or [0]):12.1f} {mem:12d}  {tag}', flush=True)
    session.close()
