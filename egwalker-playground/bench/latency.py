"""Interactive latency of the Lean-backed playground.

Run from egwalker-playground/ after building lean-engine/:

    python3 bench/latency.py

One "keystroke" is what the server does for one typed character: the edit
(Lean replays the replica's log), synchronization, and the state response
(the merged document, records and replay trace). Histories of a given size
are built with a few bulk edits first. Numbers are wall-clock times on the
machine that runs the script, including the JSON round trip to Lean.
"""
import statistics
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from server import Playground  # noqa: E402

WORDS = "Eg-walker merges collaborative edits by replaying an event graph. "


def grow(p, replica, events):
    """Add insert/delete events on `replica` until the history has `events`."""
    while len(p.logs[replica]) < events:
        room = min(300, events - len(p.logs[replica]))
        cur = p.text(replica)
        if len(cur) + room <= 350:
            p.edit(replica, cur + (WORDS * 10)[:room])
        else:
            p.edit(replica, cur[room:])


def keystrokes(p, replica, n=7):
    times = []
    for i in range(n):
        cur = p.text(replica)
        target = cur + "x" if len(cur) < 350 else cur[1:]
        t = time.perf_counter()
        p.edit(replica, target)
        p.state()
        times.append((time.perf_counter() - t) * 1000)
    return statistics.median(times), max(times)


def online_typing():
    print("Two replicas online, one typing.")
    print(f"{'events':>7} {'median ms/keystroke':>20} {'max ms':>8} {'uncached state ms':>18}")
    p = Playground()
    for size in (50, 100, 200, 300, 400, 500, 585):
        grow(p, "A", size)
        med, mx = keystrokes(p, "A")
        p.engine.cache.clear()
        t = time.perf_counter()
        p.state()
        cold = (time.perf_counter() - t) * 1000
        print(f"{len(p.logs['A']):7d} {med:20.1f} {mx:8.1f} {cold:18.1f}", flush=True)
    p.engine.close()


def offline_merge():
    print()
    print("Four replicas edit offline, then reconnect one by one.")
    print(f"{'events':>7} {'offline keystroke ms':>21} {'reconnect all ms':>17} {'converged':>10}")
    for per_replica in (25, 50, 100, 150):
        p = Playground()
        p.reset("shared start ")
        while len(p.logs) < 4:
            p.add_replica()
        names = list(p.logs)
        for r in names:
            p.set_online(r, False)
        for r in names:
            for k in range(0, per_replica, 25):
                cur = p.text(r)
                p.edit(r, cur[:5] + f"[{r}{k}]" + "w" * 19 + cur[5:])
        med, _ = keystrokes(p, "B", 3)
        t = time.perf_counter()
        for r in names:
            p.set_online(r, True)
        p.state()
        reconnect = (time.perf_counter() - t) * 1000
        texts = {p.text(r) for r in names}
        events = len(p.logs["A"])
        print(f"{events:7d} {med:21.1f} {reconnect:17.1f} {str(len(texts) == 1):>10}", flush=True)
        p.engine.close()


if __name__ == "__main__":
    online_typing()
    offline_merge()
