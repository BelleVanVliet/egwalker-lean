# Proof audit

This document summarizes the guarantees, assumptions, and limitations
of the verified Lean merge implementation.

## Main correctness theorem

```lean
theorem egWalker_satisfies_strong_list_spec :
    StrongListSpec egWalkerReplay
```

The replay function is the totalized executable implementation,
`egWalkerReplayTotal`.

For valid event graphs, the theorem establishes the strong list
specification, including correct element membership, a consistent global
ordering, and correct insertion positions.

The theorem `egWalkerReplay_valid_iff_succeeds` establishes that the
total wrapper's default result is not used on valid event graphs.

The separate theorem `merged_document_correct` covers the merged
document of a graph with potentially multiple concurrent heads.

## Core verification

| Result | Guarantee |
| --- | --- |
| `walkInvariant_of_replay` | Prepare counts correspond to the current causal version. |
| `prepare_succeeds` | Preparation succeeds under the theorem's assumptions. |
| `prepare_reconstruction` | The prepare state reconstructs the author's document. |
| `insertionTraversalStep_holds` | The executable insertion scan preserves Fugue traversal order. |
| `adjacentSwapLaw_holds` | Swappable concurrent steps preserve the relevant replay equivalence. |
| `order_independence` | Independence of valid topological traversal order. |
| `restrictionLaw_holds` | Consistency between replay of a causal subhistory and the global replay. |
| `replayEgWalkerState_perm` | Independence of the input event list's permutation. |

The proof structure is described in
[PROOF_ARCHITECTURE.md](PROOF_ARCHITECTURE.md).

## Verified optimizations

| Theorem | Guarantee |
| --- | --- |
| `optimized_replay_eq` | History clearing preserves replay state. |
| `optimized_memo_eq` | Memoized optimized replay preserves state on structurally valid graphs. |
| `fast_replay_eq` | Memoized causal closure preserves state on structurally valid graphs. |
| `partial_replay` | Replay can resume from a checkpoint after a topological prefix. |
| `compressed_document_eq_of_critical` | Tombstone-run compression preserves the document at a critical version. |
| `online_document_eq` | Repeated tombstone-run compression preserves the document. |
| `fullClearing_document_eq` | Full tombstone clearing preserves the document on structurally valid graphs. |
| `repeatedClearing_document_eq` | Repeated full clearing preserves the document on structurally valid graphs. |

The precise hypotheses are given in the Lean theorem statements.

The theorem `strongListSpec_of_agree` transfers the specification to
replay functions that agree on structurally valid graphs.

## Full tombstone clearing

Full clearing does not preserve literal internal state equality:
removing a tombstone can change the right-parent metadata of a later
insertion.

A candidate invariant, C1, requiring agreement of the conditional
right-parent test before and after clearing, is false.

The full-clearing proof instead classifies right parents into near and
far cases and establishes that the relevant insertion-scan comparisons
agree between the basic and cleared states.

For repeated clearing, the simulation relation is re-established at each
critical version.

The resulting theorems establish document equivalence, including
failure behavior, rather than equality of internal records.

## Non-interleaving

The theorem `concurrent_typed_passages_nonInterleaved` establishes
non-interleaving for forward and backward typed passages whose first
characters are concurrent.

This is a separate correctness property and is not implied by the
strong list specification.

The theorem does not establish maximal non-interleaving for arbitrary
editing patterns.

## Machine-checked counterexamples

| Counterexample | Property refuted |
| --- | --- |
| `tomb_states_differ` | Literal state equality after tombstone clearing. |
| `fullExample_states_differ` | State equality after full clearing with concurrent edits. |
| `multiClearExample_states_differ` | State equality after repeated full clearing. |
| `clearFail_cleared_fails` | Sufficiency of the future-only critical-version condition. |
| `contig_document` | Contiguity of typed passages under arbitrary later edits. |

## Reproducing the verification

From the Lake project directory:

```sh
lake build
lake exe egwalker
lake env lean validation/AxiomCheck.lean
```

The recorded formalization audit reports only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`, with no admitted proofs
or project-specific axioms.

The build and axiom-check commands allow these results to be checked
against the current source.

## Testing evidence

Regression tests, randomized checks, and comparisons against the
authors' TypeScript reference provide additional empirical validation.

These tests are not substitutes for formal proofs.

See [validation/VALIDATION_README.md](validation/VALIDATION_README.md)
for reproducibility instructions and recorded results.

## Verification boundary

The guarantees concern the executable Lean model. They do not extend
to the authors' production implementation, network delivery protocols,
web application code, production data structures, or performance bounds.
