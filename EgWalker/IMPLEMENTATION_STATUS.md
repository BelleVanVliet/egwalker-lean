# Implementation status

Earlier versions of this file tracked candidate code before compilation. That
history is in Git. This file describes the final state of each executable.
For the theorems and their exact assumptions see `PROOF_AUDIT.md` (Part I); for
the proof structure see `PROOF_ARCHITECTURE.md`.

## Executables

| Component | Status |
| --- | --- |
| Basic Eg-walker replay (`ReplayEngine.lean`) | Implemented, compiled, regression-tested. **Proved** to satisfy the strong list specification (`egWalker_satisfies_strong_list_spec`). |
| Critical-version detection (`criticalAfter`) | Implemented. |
| History clearing at critical versions (`optWalk`, `replayOpt`) | Implemented. **Proved** identical to basic replay on every graph (`optimized_replay_eq`), and hence satisfies the specification (`egWalkerOpt_satisfies_strong_list_spec`). |
| Cheap critical-version detection, memoized (`replayOptMemo`) | Implemented. **Proved** equal to basic on structurally valid graphs (`criticalAfterFast_eq`, `optimized_fast_eq`, `optimized_memo_eq`). This is the variant used for trace validation. |
| Memoized causal-closure replay (`replayFast`, `EgWalker/FastReplay.lean`) | Implemented. **Proved** to compute exactly the basic replay state on structurally valid graphs (`fast_replay_eq`). About 28× faster than basic on C2 (1.2 s vs 34.6 s at 398 events). Satisfies `StrongListSpec` (`egWalkerFast_satisfies_strong_list_spec`). |
| Partial replay from a checkpoint | **Proved** correct for any topological prefix (`partial_replay`). Uses the basic step function from the stored context. |
| Tombstone-run compression at a critical version (`compressTombstones`, `replayCompressedAt`) | Implemented. **Proved**: the state equals the basic state with the compressed records removed (`compressed_replay_eq`), and the document is preserved (`compressed_document_eq_of_critical`). Tested: 1,494 detected critical versions, 0 mismatches; tombstones reduced from 1,706 to 1,159 on the test corpus. |
| Online tombstone-run compression after every critical version (`replayCompressedOnline`) | Implemented. **Proved**: basic final state minus tombstones (`online_replay_eq`), same document (`online_document_eq`), `StrongListSpec` (`egWalkerOnline_satisfies_strong_list_spec`). Tested on 400 random graphs: 0 mismatches; final tombstones 800 → 604. |
| Full tombstone clearing (`clearTombstones`, `replayClearedAt`) | Implemented. **Proved in general** at a critical version, with concurrent insertions and deletions allowed: same document as the basic replay, including failure (`cleared_document_eq'`). The earlier special cases remain (`cleared_document_eq_insertOrdered`, `cleared_document_eq_sequential`). It requires a full critical version: `clearFail_cleared_fails` fails when only the future condition holds. State equality is refuted (`tomb_states_differ`, `fullExample_states_differ`). |
| Full-clearing executable (`replayFullClearing`) | Implemented: clears every tombstone at the last critical version. **Proved** equal to the basic document on structurally valid graphs (`fullClearing_document_eq`) and to satisfy `StrongListSpec` (`egWalkerFullClearing_satisfies_strong_list_spec`). Tested (`FullClearingCheck.lean`): 300 random graphs, 1,445 critical points (862 with concurrent later insertions), 0 mismatches. |
| Repeated full-clearing executable (`replayRepeatedClearing`, `Proofs/Clearing/RepeatedFullClearing.lean`) | Implemented: clears every tombstone after **every** critical version (`criticalAfter`), concurrent insertions and deletions unrestricted. **Proved** equal to the basic document on structurally valid graphs, including failure (`repeatedClearing_document_eq`), and to satisfy `StrongListSpec` (`egWalkerRepeatedClearing_satisfies_strong_list_spec`). Tested (`RepeatedClearingCheck.lean 300 14 7`): 300 random graphs, 1,445 clearings, 261 graphs with ≥ 2 clearings (190 with concurrent insertions after ≥ 2 clearings, 216 with ≥ 2 tombstone-removing clearings), 0 mismatches. |
| Input-permutation independence (`Proofs/Reorder/InputPermutation.lean`) | **Proved** for the basic replay with no hypothesis: `G.Perm H → replayEgWalkerState G = replayEgWalkerState H` (`replayEgWalkerState_perm`, `replay_input_permutation`), including identical failure. Transferred to every optimized executable through the existing equivalence theorems (structural validity required where those theorems require it). Regression: every input order of five small graphs (up to 120 orders), including two invalid ones. |
| Placeholder / run-length state, B-tree internals | Not implemented (out of scope). |

## Regression and validation

* `lake exe egwalker`: 27 regression checks (basic, all-input-orders, optimized, compression, online compression, memoized closure, one-time and repeated full clearing).
* `lake env lean validation/AxiomCheck.lean`: axioms of every main theorem and
  of the key intermediate results (101 theorems; standard axioms only).
* `validation/spec_check/*.lean`: randomized checks of the proof obligations.
* `validation/optimization/ClearingCheck.lean`, `TombstoneInvariantCheck.lean`,
  `AdjustedClearingCheck.lean`, `RunCompressionCheck.lean`, `ClearingC1Check.lean`,
  `FullClearingCheck.lean`, `RepeatedClearingCheck.lean`,
  `NonInterleavingCheck.lean`.
* `lake build egwalker-validate` + `validation/native_validation.py`: compiled,
  time-bounded comparison with the authors' TypeScript reference. C2 matches up
  to 398 events and A2 up to 380 events (basic and optimized), and C2 up to
  1,999 events and A2 up to 4,010 events with the memoized-closure executable
  (proved equal to basic). The interpreted
  `validation/run_validation.sh` is kept. See `validation/VALIDATION_README.md`.

## Known limitations

* The list-based executable is strongly superlinear: compiled, 1.6 s at 180
  events, 35 s at 398, over 300 s at 596. Only trace prefixes are compared.
* Full tombstone clearing (the paper's placeholder optimization) is proved at
  a single critical clearing point and, repeatedly, at every critical version
  (`replayRepeatedClearing`), with concurrent edits unrestricted. It is proved
  for the list-based record model; the paper's placeholder and run-length
  representation is not modeled. Tombstone-run compression is proved in general.
* Non-interleaving is proved for typed (forward/backward) passages with
  concurrent first characters. Contiguity is false in general.
