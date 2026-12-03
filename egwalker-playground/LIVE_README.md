# Live document prototype

Install these additive files inside `egwalker-playground/` in the separate
`playground-design` worktree. The existing educational sandbox is retained.

Build the actual Lean command-line executable from the sibling project:

```sh
cd ../EgWalker
lake build egwalker-validate
cd ../egwalker-playground
(cd lean-engine && lake build live-session)
python3 -m unittest discover -s tests -p test_live.py -v
python3 live_server.py
```

Open http://localhost:8001/ in two independent tabs. Disconnect one tab,
edit both, then reconnect. The Playground tab embeds the original educational
page; separate browsers get separate sandbox cookies. The live document is
shared between everyone using the same server process.

The live engine uses `egwalker-validate fast` with the normalized JSON schema
from `validation/native/ValidationDriver.lean`. There is no simulator fallback
for live editing. The sandbox still uses the original simulator until the
separate Lean integration branch is combined with this work.

The server holds documents in memory, synchronizes by polling every second,
limits documents to 500 code points and histories to 1000 operations, and
uses the compiled executable for local branch validation and merged text.
The connection, edit translation, UI, and networking are unverified. This is
a local demo, not yet a hardened public hosting deployment. Unsynced edits
are kept in the open tab only; refreshing or closing it may lose them. Remote
cursor positions are not implemented. `HOST` and `PORT` can be configured
when deployment is ready. `EGWALKER_DIR` or `EGWALKER_BINARY` overrides the
engine path. `LIVE_INITIAL_TEXT=CAT` seeds the document for testing.

The tests run against the actual compiled Lean engines and are skipped if
those are not built. (They once defaulted to a Python merge simulator,
`egwalker.py`, as a test double; it was removed when the playground moved to
the verified Lean merge, so `LIVE_TEST_LEAN` and `CANVAS_TEST_LEAN` are no
longer needed.) `LIVE_TEST_SESSION=0` tests the whole-history replay path
without the incremental session.

## Live history tab (v2)

Open the Live history tab to inspect the current shared event graph. Select a
node, move the slider, or play the steps. Refresh history to capture later edits.
The graph uses the least-ready-event-ID topological schedule from the Lean
source. Prepare-before, prepare-after and effect documents are computed by the
same Lean executable on the corresponding causal subsets. Retreat/advance IDs
are calculated from the causal versions in Python. This is an educational
reconstruction, not a trace of the internal optimized merge process; the
visualization and network code are not formally verified. Replay requests run
outside the editing lock, with one concurrent history computation and a bounded
cache. Large histories can take time to replay.

V2 also serializes browser polling, prevents stale polling responses from
applying after a state transition, disables the offline toggle during an active
save, and rejects edits addressed to a prior server instance. Permanent input
errors preserve the draft in the open editor instead of retrying indefinitely.
Copy drafts before restarting the server: it still stores history in memory.

## Canvas and restored history tab (v4)

Build both executables before starting the site. From the playground directory:

```sh
(cd ../EgWalker && lake build egwalker-validate)
(cd canvas-engine && lake build)
python3 -m unittest discover -s tests -p 'test_*live.py' -v
python3 live_server.py
```

Live document and Live document history are adjacent main tabs. Live canvas
uses immutable colored strokes, whole-stroke erasure, independent offline
histories, and a canvas history disclosure. Canvas ordering comes from the
tagged Lean fast replay output. No drawing merge is performed in Python.
The canvas adapter uses the sibling Lean project. Both live histories are
reconstructed causal snapshots, not instrumentation of the internal fast
engine. The canvas is limited to 500 events and is stored in memory.
This patch does not include Claude's separate sandbox integration or its
Docker configuration. Merge that branch and test compatibility separately
before deployment. No accounts, rich text, or persistent storage are added.

## Incremental live merging (playground/performance)

The live document now uses `lean-engine/live-session` (`LiveSession.lean`), a
persistent Lean process that keeps the memoized replay state of recent
versions and replays only each edit's new events with the unmodified
`replayOneEventWith`/`pvFromTable` steps. `LiveSessionProof.lean` machine-checks
that this fold equals `replayEgWalkerTagged` (`fastFold_topo_tagged`,
`extendEntry_valid`). Merges run outside the state lock, so polls and presence
stay responsive. If the binary is missing, the server falls back to the
original whole-history Lean replay (`egwalker-validate fast`).

```
(cd lean-engine && lake build live-session LiveSessionProof)
python3 -m unittest discover -s tests -v
python3 bench/live_session_bench.py
```

## Long histories (playground/history-optimization)

Each event is stored once (versions keep frontier/count). Lean checkpoints are
pinned every `LIVE_ANCHOR_EVENTS` (150) events on the head chain, so offline
replicas rebuild from a nearby ancestor. (The 1500-event default chosen on that
branch is superseded below.)

## Fast verified session (playground/integration)

The live session now runs `extendFast` (`lean-engine/LiveFast.lean`,
`LiveInsert.lean`) instead of `extendEntry`. It computes the same values with
better data structures, and Lean proves it equal to the verified step:

| Cost in the verified step | Was | Now | Proof |
|---|---|---|---|
| parent closure (`pvFromTable`/`unionIds`), target check, retreat/advance selection | O(n²) list scans per event | hash sets/map, O(n) | `extendFast_sim` |
| closure table memory | full causal past copied per event, O(n²) | single-parent events share the parent's list | `pvTarget_rel`, `tableOK_step` |
| anchor positions, prepare gap, insertion scan (`items[i]?` inside loops over `i`) | O(n²) per insertion | `items.toArray` once, O(1) access | `applyNewEventFast_eq` |

`LiveFastProof.lean` (standard axioms only, no `sorry`):
* `applyNewEventFast_eq : applyNewEventFast s e = applyNewEvent s e`;
* `extendFast_sim`: `extendFast` and `extendEntry` fail together with the
  same message, or both succeed with **identical** `ReplayContext`s;
* `fastSession_tagged`: for a structurally valid `G` and a topological arrival
  order `L` covering it, if the replay of `G` succeeds, folding `extendFast`
  over `L` gives `replayEgWalkerTagged G` (identities and characters).
No EgWalker/ definition or theorem changed. Not machine-checked: that the
adapter's runtime checks (fresh IDs, parents present) imply `StructurallyValid`
and `TopoOrder`; JSON, caching, eviction and the Python server.

The Python server keeps version frontiers/counts incrementally, and the
history and diagnostics endpoints no longer scan the full history while
holding the state lock.

`LIVE_MAX_EVENTS` now defaults to **5000** (`LIVE_SESSION_VERSIONS`, 48, bounds
cached states; memory grows with it).

### Benchmark (local Mac, 10 cores; `bench/compare_bench.py`)

Identical seeded workloads. `typing`: one user at the head. `multi`: 5 users,
30% deletions, 30% of edits stay on the user's branch (concurrent history).
Edit latency = p50 / p95 of the last 100 edits (each edit = branch + union
replay). Offline = reconnect from the version at half the history. Cold = new
Lean process rebuilding the head from lineage. Lean RSS from `ps`.

| workload | events | main (deployed) p50/p95 ms | history-opt p50/p95 | integration p50/p95 | offline ms (hist-opt → integ.) | cold s (hist-opt → integ.) | Lean RSS MB (hist-opt / integ.) |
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

### Not integrated: critical-version (checkpoint) replay

`research/critical-version-replay` proves checkpoint replay equal to the
tagged replay only along the canonical schedule, with critical versions
decided from the *final* graph. Live use still needs (a) a proof that a
checkpoint stays valid for each arriving event (its causal past contains the
checkpoint) with a fallback to this session otherwise, and (b) the
arrival-order version of the simulation. It stays on its branch.
