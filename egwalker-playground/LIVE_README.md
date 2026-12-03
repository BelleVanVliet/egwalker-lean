# Live document prototype

Install these additive files inside `egwalker-playground/` in the separate
`playground-design` worktree. The existing educational sandbox is retained.

Build the actual Lean command-line executable from the sibling project:

```sh
cd ../EgWalker
lake build egwalker-validate
cd ../egwalker-playground
LIVE_TEST_LEAN=1 python3 -m unittest discover -s tests -p test_live.py -v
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

Default test mode exercises transport/version mechanics against an explicit
Python test double, not Lean; `LIVE_TEST_LEAN=1` requires the actual compiled
engine. The production live server never uses that test double.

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
LIVE_TEST_LEAN=1 CANVAS_TEST_LEAN=1 python3 -m unittest discover -s tests -p 'test_*live.py' -v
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
LIVE_TEST_LEAN=1 CANVAS_TEST_LEAN=1 python3 -m unittest discover -s tests -v
python3 bench/live_session_bench.py
```

## Long histories (playground/history-optimization)

Each event is stored once (versions keep frontier/count). Lean checkpoints are
pinned every `LIVE_ANCHOR_EVENTS` (150) events on the head chain, so offline
replicas rebuild from a nearby ancestor. `LIVE_MAX_EVENTS` defaults to 1500:
the verified step costs O(n²) per event, and a cold Lean rebuild at 2000-3000
events took 73-84 s locally (`python3 bench/history_bench.py 1000 2000`).
