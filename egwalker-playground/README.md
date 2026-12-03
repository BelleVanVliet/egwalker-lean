# Eg-walker Playground (optional, not part of the formalization)

A web page for exploring event graphs and Eg-walker's replay. **Every document
it shows is computed by the formally verified Lean implementation** in
`../EgWalker`. The web page, the translation of text edits into events, the
server, and the synchronization between replicas are **not** formally
verified. The playground is not needed to build or check the proofs.

| Part | What computes it | Verified? |
| --- | --- | --- |
| **Replicas / merge editor** (top of the page): add replicas, take them offline, edit, reconnect; each replica's text, the merged preview, the document replay, retreat/advance per step and the character records | The compiled Lean engine `lean-engine/` running **`replayFastState`**, live, on every request | The merge is. `replayFastState = replayEgWalkerState` on structurally valid graphs (`fast_replay_eq`), and that replay satisfies the strong list specification (`egWalker_satisfies_strong_list_spec`, `merged_document_correct`). The adapter, server and page are not. |
| **Published Trace Replay Explorer** (lower panel): step through a prefix of the C2 or S1 editing trace | Frames precomputed offline by the Lean executable `replayEgWalkerTrace`, stored in `static/c2_replay.json` and `static/s1_replay.json` (served as static files; nothing is replayed per request) | The replay is Lean; the export glue and visualization are not verified. |

## Launch locally

Requirements: Lean via [elan](https://github.com/leanprover/elan) (the
toolchain pinned in `../EgWalker/lean-toolchain`, Lean 4.35.0, installs
automatically), Python 3.9 or newer (standard library only), a web browser.

```sh
cd egwalker-playground
(cd lean-engine && lake build)      # once; about 10 s, builds only the executable modules
python3 server.py
# open http://localhost:8000   (listens on 127.0.0.1 only; Ctrl-C to stop)
```

If the Lean engine is missing, the server refuses to start and says how to
build it. There is no fallback merge implementation.

Settings (environment variables): `HOST` (default `127.0.0.1`), `PORT` (8000),
`LEAN_TIMEOUT_SECONDS` (10), `PLAYGROUND_MAX_EVENTS` (600),
`PLAYGROUND_TRACE_LIMIT` (300), `PLAYGROUND_MAX_SESSIONS` (200),
`EGWALKER_ENGINE` (path to the engine binary).

## How the website invokes Lean

```
browser ──HTTP/JSON──> server.py ──one JSON line per merge──> playground-engine (Lean, long-running)
                       (event logs,                            replayFastState
                        edits → events)  <──JSON: text, records, deletions, trace──
```

1. **Events.** Each replica keeps its own event log. An event is
   `(replica, seq)` with its parent IDs and one operation: insert one character
   at an index, or delete the character at an index. Replica names map to
   Lean's `EventId` numbers injectively (`INIT` is 0, `A` to `Z` are 1 to 26).
2. **Local edits.** When you type in a replica, `server.py` diffs the replica's
   current text (computed by Lean) against the new text and creates one event
   per inserted or deleted character. Indices are relative to that replica's
   own document at that moment, and the parents are that replica's frontier
   (the latest events it has seen). Lean then replays the replica's whole log,
   and the edit is accepted only if the result is exactly the typed text;
   otherwise it is rolled back.
3. **Synchronization.** Online replicas exchange events by set union (so
   duplicates are ignored); an offline replica keeps editing its own log. On
   reconnection, Lean first replays the union; only if that succeeds are the
   replicas updated.
4. **Merging.** `lean_engine.py` sends a log to the Lean process
   `lean-engine/.lake/build/bin/playground-engine` (`PlaygroundEngine.lean`) as
   one JSON line, sorted by event ID, and reads one JSON line back. The engine
   runs `replayFastState` on it and returns the effect text, the records
   (tombstones included) and the recorded deletion targets. For the replay
   panel it also returns a per-step trace, made by running `fastFold`'s steps
   one at a time. The engine rejects the trace if its last document differs
   from the `replayFastState` result.
5. **Caching.** Answers are cached by the exact event set. Replicas with the
   same history therefore share one Lean run. Because the input is sorted, a
   cache hit returns exactly what Lean returned for that input. The result
   would be the same in any input order anyway (`replay_input_permutation`;
   tested below).

Errors: a graph Lean rejects (missing parent, cycle, duplicate ID, index out
of range) gives HTTP 400 with Lean's message. A crashed or timed-out engine
gives 503, and the engine restarts on the next request. Request bodies are
limited to 10 kB, documents to 400 characters, and each session's history to
`PLAYGROUND_MAX_EVENTS` events. Each browser gets its own playground (an
HttpOnly session cookie), so visitors of a shared deployment do not edit each
other's replicas.

## Tests

```sh
python3 -m unittest discover -s tests -v
```

The 29 tests run against the compiled Lean binary:

- `tests/test_lean_engine.py` (13 tests):
  - sequential editing;
  - concurrent insertions;
  - concurrent deletion of the same character;
  - concurrent delete and insert;
  - deletion indices relative to the author's version;
  - input-permutation independence: 25 random multi-replica graphs, each
    replayed in 5 orders, with identical text and records;
  - the fast engine agrees with the basic engine on 15 random graphs;
  - the trace ends in the merged document;
  - invalid graphs are rejected: missing parent, out-of-range index, cycle,
    duplicate ID;
  - Unicode round trip;
  - a missing binary fails loudly;
  - timeout and crash recovery.
- `tests/test_playground.py` (14 tests):
  - the server's logic: sequential edits; offline concurrent insertion and
    reconnection; concurrent deletions; offline deletions keep their target;
    divergent histories; repeated disconnect/reconnect cycles; 5 replicas
    converging under random edits and toggles, with a permutation check; the
    state equals a direct Lean replay; invalid input leaves state unchanged;
    rapid consecutive edits;
  - the real HTTP handler: the edit flow, error codes, session isolation, and
    concurrent requests from three threads.
- `tests/test_export_trace.py` (2 tests): the offline trace exporter.

Recorded on December 2, 2026, on a MacBook (Apple silicon): all 29 tests
passed. `node --check` passed for `static/*.js`. The page rendered in headless
Chrome with the Lean indicator.

## Measured merge latency

Command: `python3 bench/latency.py`. Wall-clock times per keystroke, as the
server handles it: the edit, Lean's replay, synchronization and the state
response.

| History (events) | 57 | 107 | 207 | 307 | 407 | 507 | 592 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| One replica typing, 2 replicas online: median ms per keystroke | 2.6 | 11.8 | 71.9 | 98.9 | 203.1 | 393.2 | 597.8 |

| Divergent offline histories (4 replicas) | 108 | 204 | 396 | 596 |
| --- | --- | --- | --- | --- |
| Offline keystroke, median ms | 9.0 | 44.9 | 144.9 | 512.7 |
| Reconnecting all four (Lean merges the union), ms | 4.3 | 15.5 | 86.0 | 278.4 |

All four reconnection runs converged.

The verified Lean replay is a list-based reference implementation. On long
sequential histories its cost grows roughly cubically: each step checks a
parent version of size *i* against the applied list. The playground therefore
uses three straightforward limits:

- The browser coalesces keystrokes typed while a merge is running into one
  edit.
- The step-by-step trace, which costs a second replay, is produced only up to
  300 events.
- A session's history is capped at 600 events; press **Reset** to start
  again.

The proved-equivalent critical-version engines (`replayOptMemoState`,
`replayOptFastState`) were measured too. They are much slower here (3.1 s and
over 120 s at 200 events) because they recompute `parentVersionIds` against
the whole graph. Making the merge itself faster would mean changing verified
code, which is out of scope.

## Deploying on Render (not done; needs your approval)

`Dockerfile` (in this directory) and `../render.yaml` (Render Blueprint) are
ready. The image builds the Lean engine with the pinned toolchain and runs
`server.py` on `0.0.0.0:$PORT`. It has a health check at `/healthz`, uses the
free plan and has `autoDeploy: false`.

1. Push the repository to GitHub (Render reads it from there).
2. In the Render dashboard: **New > Blueprint**, select the repository. Render
   reads `render.yaml` and proposes the `egwalker-playground` web service.
   Review the plan (free) and click **Apply**.
3. The first build downloads Lean 4.35.0 and compiles the engine, which takes
   a few minutes. Then open the service URL.

To build and run the same image locally (from the repository root, with
Docker installed):

```sh
docker build -f egwalker-playground/Dockerfile -t egwalker-playground .
docker run --rm -p 8000:10000 egwalker-playground     # open http://localhost:8000
```

Docker was not available on the machine where this was prepared. The image
has therefore **not** been built yet. What was checked: the exact build
context, minus `.dockerignore`d paths (2.5 MB), builds the engine from
scratch with `lake build playground-engine`.

Free Render instances sleep when idle; the first request after that takes
longer. All sessions share one Lean process, so one long merge delays other
visitors' requests, up to `LEAN_TIMEOUT_SECONDS`.

## Regenerating the trace explorer frames

The C2 frames in `static/c2_replay.json` (200 events) and the S1 frames in
`static/s1_replay.json` (2000 events) were produced offline by
`setup_replays.sh`:

- `scripts/prepare_trace.py` converts the trace to single-character events.
- `scripts/reference_runner.mjs` runs the authors' TypeScript reference.
- `scripts/export_trace.py` generates a Lean program that calls
  `replayEgWalkerTrace` on the trace and compiles it to a native executable
  in a throwaway Lake project under `generated/` that requires `../EgWalker`
  by path, unmodified (as `lean-engine/` does). `--mode interpreted` runs the
  same program with `lake env lean --run` instead; it gives byte-identical
  output (checked on a 250-event S1 prefix) but is far slower: 250 S1 events
  took 18 minutes interpreted and 16 seconds compiled.

Frames are saved only if Lean's final document equals the reference's, byte
for byte. Regenerating needs `node`/`npm` and network access once:

```sh
(cd ../EgWalker && lake build)
MAX_EVENTS=200 sh setup_replays.sh C2
MAX_EVENTS=2000 sh setup_replays.sh S1   # about half an hour (quadratic list-based replay)
```

Set `EGWALKER_DIR=/path/to/EgWalker` if the Lean project is elsewhere.

Both replay files are committed and copied into the Docker image with
`static/`. The page loads them with relative URLs, so they resolve correctly
both at the service root and behind a path prefix (for example `/eg-walker/`).

A1 and A2 have no upstream license, so they are not redistributed: the page
does not list them, the server does not serve `a1_replay.json` or
`a2_replay.json`, and `.gitignore` excludes them. `setup_replays.sh A1|A2`
still generates them for local use. Everything under `generated/`, `data/`
and `third_party/` is ignored by git.

## Limitations

- Only the merge is verified. The diff from typed text to events, the
  synchronization, the JSON adapter, the trace instrumentation, caching,
  sessions and the page are ordinary code, covered by the tests above.
- The networking model is a simulation inside one server: replicas are
  objects on the server, and "offline" means "not exchanging events". It is
  not a peer-to-peer or production network protocol. Network-level strong
  eventual consistency is not proved.
- History size is capped (600 events by default) because of the replay cost
  described above.
- Sessions live in server memory and are lost on restart.

## Data attribution

`static/c2_replay.json` is a modified (truncated, normalized, replayed)
version of the *clownschool* editing trace by Joseph Gentle
(<https://github.com/josephg/editing-traces>), and `static/s1_replay.json` of
the *automerge-paper* trace by Martin Kleppmann and Alastair R. Beresford
(<https://github.com/automerge/automerge-perf>). Both are licensed
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and were taken from
the Eg-walker paper's artifact (`datasets/`). See `DATASET_ATTRIBUTION.md`
and `../EgWalker/THIRD_PARTY_NOTICES.md`.
