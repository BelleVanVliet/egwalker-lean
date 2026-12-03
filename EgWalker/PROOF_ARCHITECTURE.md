# Proof architecture

This document explains the proof development as a mathematical argument, in
nine steps. For each major result it gives its purpose, assumptions, key
invariant, dependencies, and what it establishes. Helper lemmas are not
listed individually. A module-by-module map is in the
[appendix](#appendix-module-map).

All names are in namespace `EgWalker`. Paths are relative to `EgWalker/`.
Entry point: `import EgWalker.Proofs`. For the current verification status see
[`PROOF_AUDIT.md`](PROOF_AUDIT.md).

## Overview

```
 (1) Event graphs, versions        (2) Executable replay
        │                                   │
        └──────────────┬────────────────────┘
                       ▼
 (3) WalkInvariant: prepare state = author's version
        │      walkInvariant_of_replay, prepare_succeeds
        ▼
 (5) Basic correctness
     insertionTraversalStep_holds ──► TraversalInvariant ──► CanonicalOrderLaw
        ──► InsertionSwapLaw ──► order_independence ──► RestrictionLaw
        ──► egWalker_strong_list_spec ──► egWalker_satisfies_strong_list_spec
                       │                  (against (4) StrongListSpec)
        ┌──────────────┼───────────────────────────────┐
        ▼              ▼                               ▼
 (6) Optimization   (7) Non-interleaving         (8) Full clearing (once)
     equivalence        Fugue tree + typing           scan_rel, cls_cmp
     optimized_*_eq,    concurrent_typed_             cleared_document_eq'
     fast_replay_eq,    passages_nonInterleaved            │
     online_document_eq                                    ▼
        │                                         (9) Repeated clearing
        │                                             rclear_resetup, rclear_sim
        │                                             repeatedClearing_document_eq
        └──────────► strongListSpec_of_agree ◄─────────────┘
                     (every optimized executable satisfies StrongListSpec)

 (6), (8), (9) share one simulation framework (section 6a): every optimization
 equivalence is `lockstep` + a relation + a one-step lemma (+ a re-setup).
```

| Result | Depends on | Establishes |
| --- | --- | --- |
| `walkInvariant_of_replay` | schedule soundness, retreat/advance lemmas | prepare counts match the parent version |
| `prepare_reconstruction` | `WalkInvariant`, `RestrictionLaw` | the prepare state is the author's document |
| `insertionTraversalStep_holds` | `WalkInvariant`, Fugue-tree lemmas | the scan inserts at the tree-traversal position |
| `order_independence` | adjacent-swap laws (`SwapCommute`, `InsertionSwapLaw`) | any topological order gives the same records |
| `restrictionLaw_holds` | the chain above | local replays are restrictions of the global one |
| `egWalker_satisfies_strong_list_spec` | `restrictionLaw_holds`, `executable_correct_insertion_position` | **main theorem** |
| `lockstep`, `forward` | nothing (generic) | a one-step simulation extends to the whole fold |
| `optimized_replay_eq`, `optimized_memo_eq`, `fast_replay_eq` | `lockstep` + `opt_step` / `fast_step` | optimized state = basic state |
| `online_document_eq` | `lockstep` + `online_step` (`sim_step`, `online_resetup`) | compression preserves the document |
| `cleared_document_eq'` | `lockstep` + `frel_step` (`fstep`, `fstep_rev`; `scan_rel`, `pair_insert`), `clear_setup` | full clearing preserves the document |
| `repeatedClearing_document_eq` | `lockstep` + `rclear_step` (`frel_step`, `rclear_resetup`) | repeated clearing preserves the document |
| `strongListSpec_of_agree`, `strongListSpec_of_tagged_eq` | `StrongListSpec` only / the main theorem | specification transfer |
| `concurrent_typed_passages_nonInterleaved` | `insertionTraversalStep_holds`, typing lemmas | non-interleaving of typed passages |

## 1. Event graphs and causal histories

**Files.** `Operations.lean`, `EventGraph.lean`, `Versions.lean`,
`Executable.lean`, `ReplaySchedule.lean`.

An `Event` has an `EventId` (`replica`, `seq`), an explicit list of parent IDs,
and an `EditOp`: `insert index char` or `delete index`. An `EventGraph` is a
list of events. `StructurallyValid G` requires unique IDs, existing parents and
acyclicity. A *version* is a causally closed set of IDs. `InVersion` is the
mathematical (inductive) closure. `parentVersionIds G e` and
`causalClosureIds` compute it.

**Key facts.** The executable closure agrees with the mathematical one, and the
deterministic topological sort `topologicalEvents` is sound and complete on
structurally valid graphs (`Proofs/Causal/Scheduling.lean`, `ClosureSaturation.lean`,
`TopoOrder.lean`). `TopoOrder G s` characterizes every valid replay order. It
lets later results speak about *any* topological order, not just the one the
scheduler picks.

## 2. Executable replay

**Files.** `PrepareEffect.lean`, `ReplaySteps.lean`, `CausalTransitions.lean`,
`InsertionIntegration.lean`, `ReplayEngine.lean`.

The state (`MergeState`) is a list of records (`MergeItem`), one per inserted
character, plus the log of applied deletions with their resolved targets.
Each record has:

* `prepareCount`: 0 = not in the prepare version, 1 = visible there, ≥ 2 =
  deleted there (one per deletion);
* `effectVisible`: visible in the merged (effect) document;
* `originLeft`, `rightParent`: the Fugue/YjsMod metadata used to order
  concurrent insertions.

`replayOneEvent` (1) calls `prepareForEvent`, which retreats the events not in
the new event's parent version and advances the missing ones
(`changePrepareVersion`); (2) for an insertion, finds the prepare gap and runs
the scan `scanInsertionGap` over concurrently inserted records; (3) for a
deletion, resolves the index in the prepare state to a record ID and clears
its effect flag. `replayEgWalkerState` folds this over the schedule.
`replayEgWalkerTagged` / `replayEgWalker` read off the visible document.
`egWalkerReplayTotal` turns failure into `[]`.

## 3. Prepare/effect state and `WalkInvariant`

**Files.** `Proofs/WalkInvariant/` (main module `ReplayWalkInvariant.lean`),
building on the replay invariants in `Proofs/Replay/` and the schedule facts in
`Proofs/Causal/`.

**Purpose.** Show that retreat/advance really reconstructs the author's view.

**Key invariant.** `WalkInvariant graph ctx`: every record's prepare count is
the one determined by the current prepare version
(`PrepareStateMatchesVersion`). It also carries the facts needed to propagate
this: provenance and uniqueness of records and recorded deletions; the prepare
version consists of applied events and is causally closed; every recorded
deletion's target lies in its deleting event's causal past.

**Results.** `walkInvariant_step` (one step preserves it),
`walkInvariant_of_replay` (it holds along every successful replay of a
structurally valid graph), `walk_prepare_count_law`, and `prepare_succeeds`
(`Proofs/WalkInvariant/ReplaySuccess.lean`: preparation never fails).

**History.** A first, simpler invariant (`ReachableScheduledPrepareCountLaw`)
is false. `Proofs/WalkInvariant/ReachablePrepareLaw.lean` contains a machine-checked
counterexample, which led to the strengthened invariant.

## 4. Strong list specification

**File.** `StrongListSpec.lean`.

`StrongListSpec replay` (Attiya et al.) quantifies over every
`ValidEventGraph replay G`: structurally valid, and every operation index is in
range for the document `replay` gives for the event's causal past. It requires
**one** strict, transitive order on insertion IDs, total on the inserted
characters (`ValidListOrder`), such that for every event `e` the document of
`localHistory G e` satisfies:

* `CorrectElements`: exactly the inserted characters not deleted by an event of
  that history. A deletion deletes the character at its index in the replay of
  the deleting event's causal past;
* `RespectsListOrder`: the document is sorted by the global order;
* `CorrectInsertionPosition`: `e`'s insertion is at the requested index.

The specification is stated for an arbitrary total `replay` function. It does
not mention the algorithm.

## 4a. Input-permutation independence

**File.** `Proofs/Reorder/InputPermutation.lean` (one module, ~250 lines,
built only from existing lemmas plus one generic list fact).

**Statement.** `replayEgWalkerState_perm : G.Perm H → replayEgWalkerState G =
replayEgWalkerState H`, with no validity hypothesis, so failure is matched as
well. `replay_input_permutation` is the tagged-document form.

**Why it is not `order_independence`.** `order_independence` fixes one input
list and varies the topological traversal. Here the traversal is always the
executable's own scheduler, and the input list varies. Neither result implies
the other.

**Proof.** The replay reads the input list `G` in exactly two places.

1. *The scheduler* `nextReadyEvent G done` picks the `eventIdLess`-least ready
   event (`nextReadyEvent_isMin`; unique when IDs are unique,
   `nextReadyEvent_of_isMin`). Being least and ready depends only on
   membership in `G`, so `topologicalEvents G = topologicalEvents H`
   (`topologicalEvents_perm`).
2. *Parent versions* `parentVersionIds G e` may differ as lists, but have the
   same members (`parentVersionIds_perm`, by induction over expansion rounds
   with `mem_expandParentsOnce`). The replay only uses versions through
   `contains`, so the existing `replayFold_congr` gives the same merge state.

Unique IDs are not assumed: a successful schedule lists `G.length` distinct
IDs drawn from `G`, so by pigeonhole `G` has unique IDs
(`uniqueIds_of_topologicalEvents`, via `nodup_of_subset_of_length_le`). So if
either side succeeds, the other succeeds with the same state.

**Optimizations.** Each corollary is a three-step rewrite through the existing
equivalence (`optimized_replay_eq`, `optimized_fast_eq`, `optimized_memo_eq`,
`fast_replay_eq`, `online_document_eq`, `fullClearing_document_eq`,
`repeatedClearing_document_eq`), with `structurallyValid_perm` supplying the
validity of `H` where the equivalence needs it.

## 5. Basic algorithm correctness

**Files.** `Proofs/Spec/` (insertion position, restriction law, the
conditional specifications), `Proofs/Reorder/` (order independence),
`Proofs/Fugue/` (the Fugue tree and the insertion scan), and
`Proofs/Correctness.lean`.

**Purpose.** `egWalker_satisfies_strong_list_spec : StrongListSpec egWalkerReplay`.

**Key idea: the Fugue tree.** Read the records as a tree. A record with
`rightParent = some r` is a left child of `r`; otherwise it is a right child of
its `originLeft` (`none` = root). Siblings are ordered by ID. `traverseC` is the
in-order traversal and depends only on the *multiset* of records
(`traverseC_perm`).

**Proof chain** (each arrow is a machine-checked implication):

```
InsertionTraversalStep   the scan inserts a new record at its traversal position
                         (insertionTraversalStep_holds; ScanTree, InsertionCases)
  → TraversalInvariant   every reachable record list is its own traversal
  → CanonicalOrderLaw    the record list is determined by its set of records
  → InsertionSwapLaw     adjacent concurrent insertions commute
  → AdjacentSwapLaw      all adjacent swaps commute (SwapCommute: the
                         non-insert/insert cases)
  → order_independence   any topological order gives the same records
  → RestrictionLaw       replaying a causally closed subgraph gives the
                         restriction of the global record list
  → StrongListSpec egWalkerReplayTotal   (egWalker_strong_list_spec)
```

The final step takes the global order to be the order of the full replay's
record list. `CorrectElements` follows from `prepare_reconstruction` and
deletion-target resolution. `RespectsListOrder` follows from the restriction
law. `CorrectInsertionPosition` is `executable_correct_insertion_position`.

**Success.** `egWalkerReplay_valid_iff_succeeds`: on a structurally valid graph,
`ValidEventGraph egWalkerReplay` holds exactly when the executable succeeds.
So the `[]` default of the total wrapper never satisfies the hypothesis
vacuously. `Proofs/Spec/NonVacuity.lean` exhibits a concurrent graph satisfying
`ValidEventGraph`.

**Intermediate conditional results** (`ConditionalSpec`, `RestrictedSpec`)
prove the specification from `RestrictionLaw` or `InsertionSwapLaw` as
explicit hypotheses. They are kept because the final theorem uses them, with
the hypotheses discharged.

## 6a. The simulation framework

**Files.** `Proofs/Simulation/Lockstep.lean` (generic),
`Proofs/Simulation/ReplayFolds.lean` (the executables as folds),
`Proofs/Tombstone/PostCritical.lean` (the basic replay after a critical
version).

Every optimized executable has the shape of the basic replay: a fold of a
partial (`Option`-valued) step over the topological schedule. Some edit the
context at certain positions (history or tombstone clearing at critical
versions), so the step may depend on the position. The development therefore
proves *one* simulation theorem and instantiates it for every optimization.

* **`ifold step i xs s`** folds `step i`, `step (i+1)`, … over `xs`.
  `List.foldlM` is the constant case (`ifold_const`). `ReplayFolds` shows that
  each executable is such a fold: the basic replay (and its split at any
  position, `replayEgWalkerState_split`); the *two-phase* replays
  `replayClearedAt`, `replayCompressedAt` (basic fold, one edit, basic fold;
  `two_phase_map_eq`, `two_phase_forward`); the *reset* replays `onlineFold`,
  `repeatedClearFold` (both `ifold (resetStep …)` with different edits);
  `optWalk` (`ifold (optResetStep …)`) and `fastFold`. Only executable
  definitions are involved.
* **`lockstep`**: for an invariant `Inv : Nat → β → γ → Prop`, if at every
  position the two steps either both fail or both succeed with
  `Inv (i+1)`-related results (`Option.Rel`, Lean core), then so do the two
  whole folds. `forward` is the forward-only version and `ifold_invariant` the
  one-system version. `optRel_of_forward_backward` builds the one-step
  `Option.Rel` from a forward simulation and a backward success transfer.
* **`PostCritical G sch k R T D0 i b`** bundles what every tombstone
  simulation knows about the *basic* context `b` after `i` events, `k ≤ i` of
  which precede a critical version: `b` is the replay of `sch.take i`;
  `PreFacts`, `PostInv`, `TombSucc` hold for the old tombstones `T` and the
  removed records `R`; every event from `k` on has the prefix in its causal
  past. `PostCritical.step` preserves it, `PostCritical.view` produces the
  arguments the one-step lemmas expect, `postCritical_setup` establishes it at
  a critical version, `PostCritical.invisible` says old tombstones stay
  invisible.

So each optimization proof reads: **relation + setup + one step (+ re-setup)**.

| Executable | Relation `Inv` | One step | Setup / re-setup |
| --- | --- | --- | --- |
| `replayOpt` (history clearing) | `OptRel` (equal merge states) | `opt_step` | `OptRel` at `0` / `clearHistory` inside the step |
| `replayFast` (memoized closure) | `CtxRel` | `fast_step` | trivial |
| `replayCompressedAt` | `PostCritical` ∧ `c = dropCtx R b` | `PostCritical.sim` (`sim_step`) | `postCritical_setup_tail` |
| `replayCompressedOnline` | `OnlineInv` | `online_step` | `onlineInv_zero` / `online_resetup` |
| `replayClearedAt` (special cases) | `PostCritical` ∧ `SeqRel` / `GRel` | `seq_sim_step` / `PostCritical.gstep` (forward) | `grel_setup` |
| `replayClearedAt` (unrestricted) | `PostCritical` ∧ `FRel` | `frel_step` (`fstep`, `fstep_rev`) | `clear_setup` |
| `replayRepeatedClearing` | `RInv` | `rclear_step` | `rinv_zero` / `rclear_resetup` |

The specification then transfers by one lemma, `strongListSpec_of_tagged_eq`
(`Proofs/Correctness.lean`): an executable whose tagged document agrees with
the basic replay's *as an `Option`* on every structurally valid graph
satisfies `StrongListSpec`.

## 6. Optimization equivalence proofs

Each optimization is proved equal to the basic replay. The specification then
transfers by `strongListSpec_of_agree` (`Proofs/Spec/SpecTransfer.lean`): replays
that agree on structurally valid graphs satisfy `StrongListSpec` together.

| Optimization | Theorem | Assumption | Key invariant |
| --- | --- | --- | --- |
| History clearing at critical versions (`replayOpt`) | `optimized_replay_eq` | none | `OptRel` (one step: `opt_step`): equal merge states; the optimized `recent`/`version` are the basic `applied`/`prepareVersion` minus the forgotten `base`, and `base` lies in every later parent version, so the retreat/advance plans coincide (`retreat_plan_eq`, `advance_plan_eq`). |
| Cheap critical test, memoized parent versions (`replayOptMemo`) | `criticalAfterFast_eq`, `optimized_memo_eq` | structurally valid | the cheap test equals `criticalAfter` when parents are valid. |
| Memoized causal closure (`replayFast`) | `fast_replay_eq` | structurally valid | `closureTable_verEq`: the table entry has the members of `parentVersionIds` (one step: `fast_step`). |
| Partial replay | `partial_replay` | checkpoint after a topological prefix | `order_independence`. |
| Tombstone-run compression (`replayCompressedAt`) | `compressed_replay_eq`, `compressed_document_eq_of_critical` | critical version | `PostInv`: removed records are never scanned, never an anchor, never the first present record; `tomb_successor_old`: no new record directly follows an old tombstone. One step commutes with removal (`sim_step`); the whole continuation by `lockstep` (`compressed_continuation`). |
| Online compression (`replayCompressedOnline`) | `online_replay_eq`, `online_document_eq` | structurally valid | as above, re-established after each critical version (`online_resetup`), one step `online_step`. |

For history clearing and memoization the **states** are equal. For
compression the state is the basic state minus the compressed records. The
executables are in `EgWalker/Optimized.lean`, `EgWalker/FastReplay.lean` and
`EgWalker/Tombstones.lean`.

## 7. Non-interleaving under the modeled typing assumptions

**Files.** `Proofs/Interleaving/NonInterleaving.lean`, `ForwardTyping.lean`,
`BackwardTyping.lean`, `ContiguityCounterexample.lean`.

**Statement.** `NonInterleaved order A B`: the members of `A ∪ B`, in `order`,
are all of `A` followed by all of `B`, or vice versa.

**Assumptions.** A `TypedPassage` is a chain of insertions in which each event's
only parent is the previous event, and it inserts directly after (forward) or
directly before (backward) the previous character. Only the two passages'
*first* characters must be concurrent. All other events of the graph are
unrestricted.

**Argument.** In the Fugue tree, subtrees are nested or disjoint
(`subtree_comparable`), and disjoint subtrees occupy disjoint intervals of the
traversal (`subtrees_nonInterleaved`). Tree ancestors are causal predecessors
(`subtree_ancestor_causal`), so concurrently inserted records have disjoint
subtrees. A forward step creates a right child of the previous record
(`forward_step_record`) and a backward step a left child
(`backward_step_record`). So a typed passage is a tree chain inside the
subtree of its first record (`typedPassage_treeChain`). Record metadata
persists through later replay (`keys_persist`).

**Result.** `concurrent_typed_passages_nonInterleaved`: non-interleaved in the
final record order and in the visible document. Contiguity (no foreign
characters inside a passage) is false: `contig_document`.

## 8. Full tombstone clearing and the near/far scan correspondence

**Files.** `Proofs/Tombstone/PostCritical.lean` (shared basic-side facts),
`Proofs/Clearing/SequentialClearing.lean`, `InsertSequentialClearing.lean`,
`ClearingScan.lean`, `ClearingShift.lean`, `ClearingInsert.lean`,
`ClearingKeys.lean`, `ClearingReplay.lean`, `FullClearing.lean`,
`FullClearingSpec.lean`.

**Purpose.** `replayClearedAt G k` replays `k` events, drops **every** tombstone
(`clearTombstones`), then continues. `cleared_document_eq'`: if position `k` is
critical, then the visible document equals the basic one, and failure
coincides. `hbase`: the prepare version at `k` contains all earlier events.
`hfut`: every later event has them all in its causal past.

**Why it is hard.** The states differ: a new record may get a different
`rightParent` after clearing (`tomb_states_differ`; with concurrent insertions
`fullExample_states_differ`). A static renaming of right parents (condition C1)
is false. The special cases came first: sequential continuations
(`cleared_document_eq_sequential`, where the scan never reads `rightParent`) and
causally ordered later insertions with concurrent deletions
(`cleared_document_eq_insertOrdered`). Both remain as separate theorems.

**Key invariant.** `FRel T O b c` between the basic context `b` and the cleared
context `c` (`T` = tombstones dropped at the clearing point, `O` = IDs of the
old events):

* `GRel`: same history and prepare version. `c`'s records are `b`'s minus `T`,
  **up to `rightParent`** (`eraseRPs`);
* `PairCls`: for every new record, the basic and cleared right parents are in
  the same class (`Cls`). Either both are **far**, determined by the next old
  record after the origin (`farRP`), which clearing may change, or they are
  equal and **near** (a new record before that old record);
* `ShapeFacts` of the basic state, notably **(J)**: no old record lies strictly
  between a new record's origin and the record itself.

**Near/far argument.** Within one class, the scan's right-anchor comparisons
agree (`cls_cmp`). So the two scans stop at corresponding positions
(`scan_rel`), and the new record's two right parents are again in one class
(`newRecord_cls`, `pair_insert`). Retreat, advance and deletion keep IDs,
origins and right parents (`ClearingKeys.lean`). The prepared basic states
satisfy the scan's preconditions (`cprep_of`).

**Simulation.** `clear_setup` establishes `FRel` at the critical point.
`fstep` (forward) and `fstep_rev` (backward) together give the one-step
`Option.Rel` `frel_step`; `lockstep` extends it to the whole continuation
(`cleared_continuation`), and `two_phase_map_eq` turns that into
`cleared_document_eq'`. `cleared_document_eq` (success) and `cleared_none`
(failure) are corollaries. The three one-step lemmas `gstep`, `fstep`,
`fstep_rev` share the "prepare both sides" argument `cleared_prepare`.
`replayFullClearing` picks the last critical point
automatically (`fullClearing_document_eq`,
`egWalkerFullClearing_satisfies_strong_list_spec`). `clearFail_cleared_fails`
shows that `hbase` cannot be dropped.

## 9. Repeated clearing and its re-setup invariant

**File.** `Proofs/Clearing/RepeatedFullClearing.lean`.

**Purpose.** `replayRepeatedClearing` clears every tombstone after **every**
critical version. `repeatedClearing_document_eq`: on every structurally valid
graph it computes the basic document, and both fail together.
`egWalkerRepeatedClearing_satisfies_strong_list_spec` follows by transfer.

**Key invariant.** `RInv G sch i b c`: there is a *latest* clearing point
`k ≤ i` such that the basic-only facts after `sch.take k` hold (`PreFacts`,
`PostInv`, `TombSucc`), `FRel T O b c` holds for the basic tombstones `T` at `k`,
and every event from `k` on has all of `sch.take k` in its causal past.

**Re-setup.** Between critical versions `RInv` is preserved by `fstep` (and
`fstep_rev` for failure). At a new critical version `k'`, `rclear_resetup`
re-establishes it for the basic state's new tombstone set `T'`:

* the basic-only facts and `ShapeFacts` come from `clear_setup` at `k'`;
* `PairCls` is vacuous, because every record is old at a critical version;
* the record relation composes. The cleared state is the basic state minus
  `T`, up to `rightParent`. Clearing it again removes exactly its invisible
  records, and every record of `T` is invisible in the basic state, so the
  result is the basic state minus `T'`;
* the deletion logs agree vacuously.

Because `FRel` mentions only the **basic** state's tombstones, earlier
clearings are absorbed and need not be remembered. `rclear_step` combines the
two cases into one `Option.Rel` step (between critical versions it is the
one-time `frel_step`), and `lockstep` gives the whole replay; `rclear_sim` is
the same statement in the original driver form. `multiClearExample_*` is a kernel-checked example with several
clearings and concurrent insertions in which the states differ from both the
basic and the single-clearing replay, while the documents agree.

## Validation and testing (not proofs)

* `Main.lean` (`lake exe egwalker`): 27 regression checks, including every
  optimized executable against basic and every input order of five small graphs.
* `validation/native/ValidationDriver.lean` (`egwalker-validate`): the
  command-line tool; it reads an event graph from JSON at run time.
  `examples/run_examples.sh` runs it on the example graphs in `examples/`.
* `validation/spec_check/`: randomized checks of the proof obligations (these
  guided the proofs).
* `validation/optimization/`: randomized differential tests of each
  optimization (`ClearingCheck`, `RunCompressionCheck`, `FullClearingCheck`,
  `RepeatedClearingCheck`, `NonInterleavingCheck`, …).
* `validation/native/ValidationDriver.lean` + `validation/native_validation.py`:
  byte-for-byte comparison with the authors' TypeScript reference.

## Appendix: module map

Each module imports exactly the modules whose declarations it uses
(transitively reduced), so the import graph *is* the logical dependency graph.
The proof modules are grouped into directories that follow the argument above.
The longest import chain is 49 modules (`Operations` … `FullClearingSpec`).
The main branches after the basic theorem are independent of each other:
non-interleaving, the optimizations, tombstone compression and clearing each
depend on the basic correctness proof, not on one another. They share only
the generic simulation framework (`Simulation/`), the executables-as-folds
module, and the transfer principle `strongListSpec_of_agree`
(`Spec/SpecTransfer`, which depends on nothing but the specification and
`RestrictionLaw`). Clearing depends on the post-critical facts
(`Tombstone/PostCritical`), not on online compression or the main theorem
(except for its final specification corollaries).

### Model, specification, executables (`EgWalker/`)

| Module | Contents |
| --- | --- |
| `Operations.lean` | `EditOp`, documents as `List Char`. |
| `EventGraph.lean` | `EventId`, `Event`, `EventGraph`, `StructurallyValid`. |
| `Versions.lean` | Causal histories and versions (`InVersion`). |
| `StrongListSpec.lean` | The strong list specification. |
| `Executable.lean` | Computable causal closure (`causalClosureIds`). |
| `PrepareEffect.lean` | `MergeItem` records; insertion/deletion retreat and advance. |
| `ReplaySteps.lean` | `MergeState`; new deletions; recorded deletion targets. |
| `ReplaySchedule.lean` | `topologicalEvents`; `parentVersionIds`; `eventsToRetreat`/`eventsToAdvance`. |
| `CausalTransitions.lean` | `changePrepareVersion`, `prepareForEvent`. |
| `InsertionIntegration.lean` | Prepare gap, conditional right parent, `scanInsertionGap`. |
| `ReplayEngine.lean` | `replayOneEvent`, `replayEgWalkerState`, `replayEgWalkerTagged`, `replayEgWalker`. |
| `Checkout.lean`, `ReplayTrace.lean` | Document checkout and replay-trace helpers (executable utilities; not used by the proofs). |
| `Optimized.lean` | `criticalAfter`, `replayOpt`, `replayOptFast`, `replayOptMemo` (history clearing at critical versions). |
| `Tombstones.lean` | every tombstone executable: `dropIds`/`dropState`/`dropCtx`, `tailTombIds`, `compressTombstones`, `replayCompressedAt`, `onlineFold`, `replayCompressedOnline`, `clearTombstones`, `clearCtx`, `replayClearedAt`, `criticalAt`, `lastCriticalPoint`, `replayFullClearing`, `repeatedClearFold`, `replayRepeatedClearing`. |
| `FastReplay.lean` | `replayFast` (memoized parent versions). |

### Proof modules (`EgWalker/Proofs/`, by directory)

| Directory | Step | Modules | Main results |
| --- | --- | --- | --- |
| `Basic/` | foundations | `ListLemmas`, `EventIdLemmas`, `EventGraphLemmas` | generic `List` facts; `==`/`contains` on event IDs (`eid_beq_iff`, `contains_eq_true_iff`); `graph_event_eq_of_id`, `HappensBefore` facts |
| `Simulation/` | (6a) | `Lockstep`, `ReplayFolds` | `ifold`, `lockstep`, `forward`, `ifold_invariant`; every executable as a fold; two-phase and reset replays |
| `Causal/` | (1) | `ClosureSaturation`, `ReplayWitness`, `SchedulerSoundness`, `SchedulerProgress`, `SchedulerValidity`, `Scheduling`, `PrepareAvailability`, `ReplayPrefix`, `PrepareCountLaws`, `TopoOrder`, `SchedulePrefix` | executable closure = mathematical closure (`inVersion_iff_mem_closure`); successful replay steps; the topological sort is sound (`SchedulerSoundness`) and complete (`SchedulerProgress`, `SchedulerValidity`); schedule coverage; prefix replay; `TopoOrder` |
| `Replay/` | (2) | `CausalAndDeletion`, `RecordedDeletionLog`, `EffectAndIdentity`, … `AtomicDeletionVersion`, `DeletionCountDelta`, `ExecutableReplayBridge`, with the insertion invariants in `ReplayFreshness`, `InsertionCounts`, `InsertionProvenance`, `InsertionInvariants` (31 modules) | record identity and provenance, effect preservation, exact retreat/advance transitions, prepare-count arithmetic, the deletion log |
| `WalkInvariant/` | (3) | `ReachableReplayLaw`, `ReachablePrepareLaw`, `ReplayWalkInvariant`, `PrepareSuccess`, `ReplaySuccess` | `WalkInvariant`, `walkInvariant_of_replay`; `prepare_succeeds`; counterexample to the unrestricted law |
| `Spec/` | (5) | `InsertionPosition`, `RestrictionLaw`, `SpecTransfer`, `ConditionalSpec`, `RestrictedSpec`, `SwapFromCanonical`, `NonVacuity`, `MergedDocument` | `executable_correct_insertion_position`; `merged_document_correct`; `prepare_reconstruction`; `strongListSpec_of_agree`; spec from `RestrictionLaw` / `InsertionSwapLaw` / `CanonicalOrderLaw`; non-vacuity |
| `Reorder/` | (5) | `ScheduleIndependence`, `SwapLemmas`, `SwapCommute`, `OrderIndependence`, `InputPermutation` | adjacent swaps commute except insert/insert; `order_independence`; input-list permutation invariance `replay_input_permutation` and its optimized corollaries |
| `Fugue/` | (5) | `SiblingIntegration`, `ScanBlocks`, `OriginsCausal`, `InsertMetadata`, `TreeOrder`, `TraversalStep`, `TreeStructure`, `TreeInsert`, `ReachableTree`, `ScanTree`, `InsertionStep`, `InsertionCases`, `InsertionTraversal` | `insertionTraversalStep_holds`, `egWalker_strong_list_spec` |
| (top) | (5) | `Correctness` | **`egWalker_satisfies_strong_list_spec`**, `restrictionLaw_holds`, `egWalkerReplay_valid_iff_succeeds` |
| `Optimization/` | (6) | `OptimizedEquiv`, `OptimizedFast`, `FastReplayEquiv`, `PartialReplay` | `optimized_replay_eq`, `optimized_memo_eq`, `fast_replay_eq`, `partial_replay` |
| `Tombstone/` | (6), (6a) | `TombstoneCounterexample`, `TombstoneCompression`, `PostCritical`, `TombstoneCompressionReplay`, `TombstoneOnline` | `tomb_states_differ`; `PostCritical` (basic replay after a critical version: `PreFacts`, `PostInv`, `TombSucc`, setup); `compressed_replay_eq`, `tomb_successor_old`, `online_document_eq` |
| `Clearing/` | (8), (9) | `SequentialClearing`, `InsertSequentialClearing`, `ClearingScan`, `ClearingShift`, `ClearingInsert`, `ClearingKeys`, `ClearingReplay`, `FullClearing`, `FullClearingSpec`, `RepeatedFullClearing` | special cases; `grel_setup`, `cleared_prepare`; `cls_cmp`, `scan_rel`, `pair_insert`, `frel_step`, `cleared_document_eq'`, `fullClearing_document_eq`; `rclear_resetup`, `rclear_step`, `repeatedClearing_document_eq` |
| `Interleaving/` | (7) | `NonInterleaving`, `ForwardTyping`, `BackwardTyping`, `ContiguityCounterexample` | `concurrent_typed_passages_nonInterleaved`, `contig_document` |
| (top) | — | `RegressionSmoke` | compile-time regression examples |

Every optimization module ends with its own specification corollary, obtained
from `strongListSpec_of_agree` (for the executables compared by document,
through the one-line instance `strongListSpec_of_tagged_eq`): `egWalkerOpt_…` (`OptimizedEquiv`),
`egWalkerOptMemo_…` (`OptimizedFast`), `egWalkerFast_…` (`FastReplayEquiv`),
`egWalkerOnline_…` (`TombstoneOnline`), `egWalkerFullClearing_…`
(`FullClearingSpec`), `egWalkerRepeatedClearing_…` (`RepeatedFullClearing`).
