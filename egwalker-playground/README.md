# Eg-walker Playground (optional, not part of the formalization)

A local web page for exploring event graphs and Eg-walker's replay. It is an
**educational companion** to the Lean project in `../EgWalker`. It is not part
of the proofs, it is not needed to build or check them, and it is **not
verified**.

The page has two parts. They relate to Lean very differently:

| Part | What runs | Verified? |
| --- | --- | --- |
| **Replicas / merge editor** (top of the page): add replicas, take them offline, edit, reconnect, inspect retreat/advance and records | `egwalker.py`, a small **Python simulator** of prepare/effect replay. Its insertion order is a simplified RGA-style rule, **not** Eg-walker's Fugue/YjsMod scan, so concurrent insertions can be ordered differently than in Lean. | No. Lean is not called. |
| **Published Trace Replay Explorer** (lower panel): step through a prefix of the C2 editing trace | Frames precomputed by the **Lean executable** `replayEgWalkerTrace` (`../EgWalker/EgWalker/ReplayTrace.lean`) and stored in `static/c2_replay.json` | The replay is the Lean executable; the visualization and the export glue are not verified. |

## Launch

Requirements: Python 3 (standard library only) and a web browser.

```sh
cd egwalker-playground
python3 server.py
# open http://localhost:8000   (the server listens on 127.0.0.1 only; Ctrl-C to stop)
```

The C2 trace explorer works immediately with the bundled
`static/c2_replay.json` (the first 200 events of C2).

## How the playground talks to Lean

There is no live connection: the server never calls Lean. Lean is run once,
offline, by `setup_replays.sh`:

1. `scripts/prepare_trace.py` converts the paper's trace into single-character
   events (the same format as `../EgWalker/validation/`).
2. `scripts/reference_runner.mjs` runs the authors' TypeScript reference
   implementation on the same events, to get the final document.
3. `scripts/export_trace.py` writes a Lean program under `generated/` and runs it
   with `lake env lean --run` **inside `../EgWalker`**. The program calls
   `replayEgWalkerTrace` and prints the prepare and effect document after every
   event, as JSON lines.
4. The frames are saved to `static/<dataset>_replay.json`, but only if Lean's
   final document equals the reference's, byte for byte.

The Lean project is only read, never modified. To regenerate the bundled C2
frames (needs Lean via elan, `node`/`npm`, and network access once for
`npm install`):

```sh
(cd ../EgWalker && lake build)
MAX_EVENTS=200 sh setup_replays.sh C2
```

If the Lean project is elsewhere, set `EGWALKER_DIR=/path/to/EgWalker`.

Other datasets (`S1`, `A1`, `A2`) are not bundled. `setup_replays.sh` downloads
them from the paper's artifact (<https://github.com/josephg/egwalker-paper>)
into `data/` on your machine when you ask for them. Upstream states no license
for A1 and A2, so they are not redistributed in this repository. Generated
files (`generated/`, `data/`, `third_party/`, `static/{s1,a1,a2}_replay.json`)
are ignored by git.

## Checks

```sh
python3 -m unittest discover -s tests -v     # simulator and Lean-exporter unit tests
node --check static/app.js && node --check static/c2.js
sh -n setup_replays.sh
```

Verified when this directory was added (December 2, 2026): the 10 unit tests
pass. `MAX_EVENTS=200 sh setup_replays.sh C2` ran end to end against
`../EgWalker`, and Lean's final document matched the reference byte for byte.
The regenerated frames are identical to the bundled `static/c2_replay.json`.
The server served all pages, and an offline edit followed by reconnection
synchronized both replicas.

## Data attribution

`static/c2_replay.json` is a modified (truncated, normalized, replayed)
version of the *clownschool* editing trace by Joseph Gentle
(<https://github.com/josephg/editing-traces>), licensed
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), taken from the
Eg-walker paper's artifact (`datasets/C2.json`). See
`../EgWalker/THIRD_PARTY_NOTICES.md`.
