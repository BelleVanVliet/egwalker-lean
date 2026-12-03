# Live collaborative editing

The live editing demonstration extends the Eg-walker playground with
shared documents, offline editing, event-graph visualization, and a
collaborative drawing canvas.

Merge results are computed using the Lean implementation. The web
interface, server, event translation, and synchronization protocol
are outside the formal verification boundary.

## Running locally

From the playground directory:

```sh
(cd ../EgWalker && lake build egwalker-validate)
(cd lean-engine && lake build live-session LiveFastProof)
(cd canvas-engine && lake build)
python3 live_server.py
```

Open http://localhost:8001/ in two browser tabs to experiment with
concurrent editing and offline reconnection.

## Features

- Shared collaborative text editing.
- Offline editing and subsequent merging.
- Interactive event-graph and causal-history visualization.
- Collaborative canvas with immutable strokes and whole-stroke erasure.
- Incremental merging through a persistent Lean process.

The history visualizations reconstruct causal snapshots rather than
instrumenting the internal optimized merge process.

## Incremental merge implementation

The live session maintains memoized replay states and processes new
events incrementally. Checkpoints allow offline branches to rebuild
from earlier versions.

The optimized implementation in `lean-engine/LiveFast.lean` and
`LiveInsert.lean` uses hash-based lookup and array-indexed insertion
integration.

### Verification

| Theorem | Guarantee |
| --- | --- |
| `applyNewEventFast_eq` | Fast event application equals basic event application. |
| `extendFast_sim` | Fast and basic session steps produce identical replay contexts or equivalent failures. |
| `fastSession_tagged` | Under the theorem's validity and topological-order assumptions, incremental replay produces the same tagged document as basic replay. |

The proofs are in `lean-engine/LiveFastProof.lean`.

The runtime adapter's validity checks, JSON handling, caching,
eviction, networking and Python server are not formally verified.

## Configuration

- `LIVE_MAX_EVENTS`: maximum live document history, default 5000.
- `LIVE_ANCHOR_EVENTS`: checkpoint interval, default 150.
- `LIVE_SESSION_VERSIONS`: cached replay states, default 48.

## Testing

Tests use the compiled Lean engines by default. Set `LIVE_TEST_SESSION=0` to test whole-history replay.

```sh
python3 -m unittest discover -s tests -v
```

## Performance benchmarks

Identical seeded workloads. `typing`: one user at the head. `multi`: 5 users,
30% deletions, 30% of edits stay on the user's branch (concurrent history).
Edit latency = p50 / p95 of the last 100 edits (each edit = branch + union
replay). Offline = reconnect from the version at half the history. Cold = new
Lean process rebuilding the head from lineage. Lean RSS from `ps`.

| workload | events | Original implementation p50/p95 ms | Checkpoint caching p50/p95 | Fast session p50/p95 | offline ms (hist-opt → integ.) | cold s (hist-opt → integ.) | Lean RSS MB (hist-opt / integ.) |
|---|---|---|---|---|---|---|---|
| typing | 1,000 | 13.6 / 29.2 | 14.0 / 30.5 | 0.7 / 1.7 | 133 → 15 | 2.4 → 0.15 | 51 / 43 |
| typing | 2,000 | 63.8 / 137 | 72.2 / 136 | 1.0 / 1.6 | 856 → 39 | 18.3 → 0.44 | 76 / 66 |
| typing | 5,000 | — | 482 / 931 | 2.5 / 4.8 | 4,888 → 105 | 315 → 2.4 | 108 / 127 |
| typing | 10,000 | — | not reached (900 s budget) | 5.1 / 10.3 | — → 342 | — → 11.1 | — / 432 |
| multi | 1,000 | 31.1 / 66.6 | 32.2 / 66.4 | 1.4 / 2.2 | 113 → 13 | 2.6 → 0.15 | 52 / 46 |
| multi | 2,000 | 164 / 392 | 166 / 352 | 2.5 / 4.5 | 844 → 48 | 22.4 → 0.52 | 83 / 76 |
| multi | 5,000 | — | 1,071 / 2,509 | 6.1 / 11.0 | 6,598 → 138 | 385 → 3.6 | 107 / 126 |
| multi | 10,000 | — | — | 17.4 / 284 | — → 508 | — → 12.1 | — / 313 |

The head's tagged document (SHA-256 of identities and characters) is identical
across main, history-opt and integration at every size all three reached.
State polls during a merge: max 33 ms on main at 2,000 events (frontier scans
under the lock), ≤ 3 ms on integration at every size. Single 5,000-event
sequential replay in one call: 510 s / 290 MB peak (old engine) vs 2.1 s / 42 MB.
Render's free instance is slower and has 512 MB for the whole container, so
these local numbers are an upper bound on speed there.

```sh
(cd lean-engine && lake build live-session LiveFastProof)
python3 bench/compare_bench.py --root . --binary lean-engine/.lake/build/bin/live-session \
    --label integration 500 1000 2000 5000 10000
```

## Limitations

- Documents and canvas sessions are stored in server memory.
- Unsynchronized browser edits may be lost when a tab is closed.
- The application is a research demonstration rather than a
  production collaboration service.
- Performance measurements are empirical, not formally proved.
- The verification does not cover network-level eventual consistency.
