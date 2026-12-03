# Validation against the authors' reference implementation

Validation is **experimental conformance evidence**, not proof. The Lean
theorems are the proofs. This file records what was compared, how, and with
what result.

## Method

1. `validation/prepare_trace.py` converts an authors' trace (`validation/data/{A1,A2,S1,C2}.json`,
   sha256 recorded in each `normalization_report.json`) into single-character
   insert/delete events with explicit causal parents. It keeps **complete
   transactions only**.
2. The authors' TypeScript reference (`validation/third_party/eg-walker-reference`,
   driven by `validation/reference_runner.mjs`) and the Lean executables replay
   the same normalized events.
3. The visible documents are compared **byte for byte**.

### Compiled driver (preferred)

```sh
lake build egwalker-validate
python3 validation/native_validation.py --timeout 300 --caps 180,400,1000 C2 A2
```

`egwalker-validate (basic|opt|optfast|optmemo) normalized.json out.txt` is a
compiled executable (`validation/native/ValidationDriver.lean`). It parses the
normalized JSON at run time. `native_validation.py` applies a hard time limit
per run. If a cap admits no complete transaction, it raises the cap to the
smallest transaction boundary. It stops when a run exceeds the limit. Results
are in `validation/generated/native_results.json`.

**Note.** Each run of `native_validation.py` **overwrites**
`native_results.json` with the results of that run only. To check a single cap
without losing the recorded table, restore the file afterwards
(`git checkout validation/generated/native_results.json`).

* `basic`: the verified engine `replayEgWalker`.
* `optmemo`: the optimized engine (history clearing at critical versions,
  cheap detection, memoized parent versions). It is proved equal to basic on
  structurally valid graphs (`optimized_memo_eq`).
* `opt` and `optfast` are the same optimization with more expensive detection.
  They are proved equal too, but are too slow beyond very small inputs
  (`opt` > 10 min for 180 events), so they are not used for traces.

### Interpreted driver (original method, kept)

`MAX_EVENTS=n sh validation/run_validation.sh DATASET` generates
`C2ValidationMain.lean` (and an optimized copy) and runs them with
`lake env lean --run`. It is about 50× slower than the compiled driver.

Requirements: `node` and `npm`. On first use the script runs `npm install` and
`npx tsc` in the reference directory, because `dist/` and `node_modules/` are not
tracked; this needs network access once.

**Fresh-clone reproduction (commit after `4ef21f3`):** in a clean clone,
`lake build`, `lake exe egwalker` and `lake build egwalker-validate` succeed, and
`native_validation.py --caps 180,400 C2` reproduces both C2 matches (180 and
398 events, basic and optimized). Timings vary with machine load: in the
fresh-clone run, 398 events took 125 s basic and 185 s optimized, against 35 s and
53 s in the table below.

**A1 and A2.** These traces are not included in the submission archive (no
license stated upstream; see `THIRD_PARTY_NOTICES.md`). Download them as shown
in `README.md` before reproducing their rows.

**Re-run on December 2, 2026** from a clean export of the submitted tree
(fresh `npm install`): C2 180 and 398 events (basic and optmemo), C2 1,999
events and A2 1,033 events (fast) all **match** byte for byte. Timings: C2 398
basic 38.6 s, optmemo 57.3 s; C2 1,999 fast 39.9 s; A2 1,033 fast 3.8 s.

## Results (time limit 300 s per Lean run; Apple-silicon laptop)

| Trace | Requested cap | Complete transactions | Events | Reference | Lean basic | Lean optimized | Byte-for-byte |
| --- | --- | --- | --- | --- | --- | --- | --- |
| C2 | 180 | 37 | 180 | 0.1 s | 1.6 s | 2.2 s | **match** (130 bytes) |
| C2 | 400 | 83 | 398 | 0.1 s | 35.4 s | 53.0 s | **match** (344 bytes) |
| C2 | 600 | 129 | 596 | 0.6 s | > 300 s | > 300 s | not compared (time limit) |
| C2 | 1000 | 268 | 997 | 0.2 s | > 300 s | > 300 s | not compared (time limit) |
| A2 | 180 → 380 (first boundary) | 1 | 380 | 0.6 s | 91.0 s | 108.9 s | **match** (380 bytes) |
| A2 | 1000 | 2 | 989 | 0.2 s | > 300 s | > 300 s | not compared (time limit) |
| A1 | 180 → 30,126 (first boundary) | 1 | 30,126 | 0.8 s | > 300 s | > 300 s | not compared (time limit) |
| S1 | 180 → 779,334 (whole trace is one transaction) | 1 | 779,334 | 274.9 s | > 300 s | > 300 s | not compared (time limit) |

### Memoized-closure executable (`fast` mode; proved equal to basic: `fast_replay_eq`)

`python3 validation/native_validation.py C2 A2 --modes fast --caps 2000,5000,10000 --timeout 300`

| Trace | Requested cap | Complete transactions | Events | Reference | Lean `fast` | Byte-for-byte |
| --- | --- | --- | --- | --- | --- | --- |
| C2 | 400 | 83 | 398 | 0.1 s | 1.2 s | **match** |
| C2 | 1000 | 268 | 997 | 0.2 s | 3.3 s | **match** |
| C2 | 2000 | 444 | 1,999 | 0.2 s | 32.2 s | **match** (1,855 bytes) |
| C2 | 5000 | 1,002 | 4,998 | 0.2 s | > 300 s | not compared (time limit) |
| A2 | 1000 | 2 | 989 | 0.2 s | 2.8 s | **match** |
| A2 | 2000 | 3 | 1,033 | 0.2 s | 3.4 s | **match** (1,023 bytes) |
| A2 | 5000 | 9 | 4,010 | 0.1 s | 191.6 s | **match** (3,736 bytes) |
| A2 | 10000 | 29 | 9,966 | 0.3 s | > 300 s | not compared (time limit) |

**Largest validated prefixes:**

* C2: **1,999 events (444 complete transactions)** with the memoized-closure
  executable; 398 events (83 transactions) with the basic and optimized
  executables. C2 is the concurrent trace with 3 agents.
* A2: **4,010 events (9 transactions)** with the memoized-closure executable;
  380 events with basic and optimized.

The memoized-closure executable is proved to compute exactly the basic replay
state, so its matches are matches of the verified algorithm. The basic and
optimized executables were compared directly up to 398 (C2) and 380 (A2) events. S1 and A1 cannot be
compared at a transaction boundary within the limit. S1 is a single sequential
transaction, so it would add no concurrency evidence anyway.

Also matching: the 2-event handcrafted trace (`validation/generated/small_reference`).
There is also a 61-event S1 prefix from an older converter that cut inside a
transaction (`validation/generated/S1_200`).

The Lean executables are list-based and strongly superlinear. Basic: about 1.6 s at
180 events, 35 s at 398 events, over 300 s at 596 events. Memoized closure: 32 s
at 1,999 C2 events, over 300 s at 4,998. Full traces (C2 has
608,150 events) are out of reach. This is a performance limitation of the
model implementation, not a correctness finding.

## Randomized property testing (testing, not proof)

| Check | Command | Result |
| --- | --- | --- |
| Proof obligations and spec conjuncts | `lake env lean --run validation/spec_check/SpecCheck.lean 3000 14` | 0 failures (mutations detected) |
| Tree-traversal invariant | `validation/spec_check/TraversalInvariantCheck.lean` | 18,627 states, 0 violations |
| Critical-version clearing, including unverified tombstone clearing | `lake env lean --run validation/optimization/ClearingCheck.lean 400 14` | 1,557 critical prefixes, 0 mismatches; non-critical clearing detected |
| Non-interleaving and tree-chain hypothesis | `lake env lean --run validation/optimization/NonInterleavingCheck.lean 1000` | 0 interleavings; 0 non-chain passages; contiguity fails 366× (expected) |

`C2_VALIDATION.md` and `RUN_CHECKS.md` are historical planning notes from
Checkpoint 2.
