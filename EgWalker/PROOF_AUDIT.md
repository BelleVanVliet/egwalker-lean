# Proof audit

This file records the **current** verification status of the Eg-walker
formalization: what is machine-checked, under which assumptions, what is only
tested, and what is out of scope. Part II keeps the chronological proof log,
including superseded plans and failed proof attempts. Where Part II conflicts
with Part I, Part I is authoritative.

## Part I — Current status

### Verification summary

**Submission verification (December 2, 2026).** From a clean export of the
submitted tree (no `.lake`), Lean 4.35.0:

| Check | Result |
| --- | --- |
| `lake build` | exit 0, 244 jobs; warnings only (11 unused-variable linter warnings) |
| `lake exe egwalker` | exit 0, 27/27 regression checks pass |
| `lake env lean validation/AxiomCheck.lean` | exit 0; 101 theorems; only `propext`, `Classical.choice`, `Quot.sound` (subsets for some) |
| `#print axioms` over **every** declaration in namespace `EgWalker` (2,223 declarations, 1,581 theorems; audit script, not shipped) | only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `Lean.ofReduceBool` (so no `native_decide`); no axiom declared in any project module |
| `sh verify_refactor.sh` | exit 0 (source checks, 9 Python unit tests, build, regression) |
| `lake build egwalker-validate` and `sh examples/run_examples.sh` | exit 0; 30/30 example checks (10 graphs × 3 modes) |
| `tools/refactor/fpdiff.py`, baseline `1f8dfd5` | 0 missing, 0 changed types, 0 changed definition bodies; 23 added; 84/84 protected statements identical |
| `tools/refactor/fpdiff.py`, published `main` (`8e1f18a`) | 0 changed types or definition bodies; 70/70 protected statements identical; 12 internal lemmas removed as listed in `tools/refactor/removed_internal.tsv` |
| Reference comparison (`native_validation.py`) | byte-for-byte match: C2 180 and 398 events (basic, optmemo), C2 1,999 events and A2 1,033 events (fast) |

The tables below are earlier records.

Recorded before the proof-architecture refactor, on branch
`claude/submission-cleanup` (based on `db361a0`, the repeated-clearing commit of
`claude/repeated-full-clearing`), with Lean 4.35.0. The current `main` (after the
refactor) was verified again; see "Proof-architecture refactor" below. The
theorems and their assumptions are the same.

| Check | Command | Result |
| --- | --- | --- |
| Full build | `lake build` | exit 0, 208 jobs. Warnings only: deprecated lemma names (`if_pos`, `if_neg`, …), unused `simp` arguments, unused variables. No errors. |
| Regression suite | `lake exe egwalker` | exit 0, 21/21 checks pass |
| Axioms | `lake env lean validation/AxiomCheck.lean` | exit 0. 70 theorems: each shows `[propext, Classical.choice, Quot.sound]`, or `[propext]` for the kernel-evaluated examples. |
| Source checks | `sh verify_refactor.sh` | exit 0 (import graph, no `sorry`/`admit`/`axiom`, Python unit tests, build, regression) |
| `sorry` / `admit` / `axiom` / `opaque` / `native_decide` / `implemented_by` / `extern` / `unsafe` | grep over all `.lean` files, comments stripped | none |

There is **no** `sorry`, `admit`, custom `axiom`, `native_decide` or
`implemented_by` anywhere in the project. The only axioms used are Lean's
standard `propext`, `Classical.choice` and `Quot.sound`. They come from
classical reasoning in proofs; the executables themselves are computable.

### Machine-checked guarantees

All statements below are about the **executable** functions. "Structurally
valid" means unique IDs, existing parents and acyclicity (`StructurallyValid`).

| # | Guarantee | Theorem(s) | Assumptions |
| --- | --- | --- | --- |
| 1 | The basic executable satisfies the strong list specification. | `egWalker_satisfies_strong_list_spec` (`Proofs/Correctness.lean`) | The specification's own hypothesis `ValidEventGraph` (structural validity + valid indices). |
| 2 | On valid graphs the total wrapper's `[]` default is never used: spec-validity ⇔ replay succeeds. | `egWalkerReplay_valid_iff_succeeds` | structurally valid |
| 3 | Retreat/advance reconstructs the author's version and never fails. | `walkInvariant_of_replay`, `prepare_succeeds`, `prepare_reconstruction` | structurally valid; successful prefix |
| 4 | Replay order independence. | `order_independence` + `adjacentSwapLaw_holds` | any two topological orders |
| 5 | History clearing at critical versions: identical state. | `optimized_replay_eq` | none |
| 6 | Cheap critical test, memoized versions: identical state. | `criticalAfterFast_eq`, `optimized_fast_eq`, `optimized_memo_eq` | structurally valid |
| 7 | Memoized causal closure: identical state. | `fast_replay_eq` | structurally valid |
| 8 | Partial replay from a checkpoint. | `partial_replay` | checkpoint after a topological prefix of a successful replay |
| 9 | Tombstone-run compression, once / after every critical version. | `compressed_replay_eq`, `compressed_document_eq_of_critical`; `online_replay_eq`, `online_document_eq` | critical version / structurally valid |
| 10 | Full tombstone clearing in special cases. | `cleared_document_eq_sequential`, `cleared_document_eq_insertOrdered` | critical version; sequential continuation / causally ordered later insertions |
| 11 | **Full tombstone clearing at one critical version**, concurrent edits unrestricted; same document, same failure. | `cleared_document_eq'` (`Proofs/Clearing/FullClearing.lean`) | structurally valid; `hbase` (prepare version at `k` contains all earlier events) and `hfut` (every later event has them in its past) |
| 12 | Full clearing at the last critical version, chosen by the executable. | `fullClearing_document_eq` (`Proofs/Clearing/FullClearingSpec.lean`) | structurally valid |
| 13 | **Repeated full tombstone clearing after every critical version**, concurrent edits unrestricted; same document, same failure. | `repeatedClearing_document_eq` (`Proofs/Clearing/RepeatedFullClearing.lean`) | structurally valid |
| 14 | Every optimized executable satisfies the strong list specification. | `strongListSpec_of_agree`; `egWalker{Opt,Fast,OptMemo,Online,FullClearing,RepeatedClearing}_satisfies_strong_list_spec` | — |
| 15 | Non-interleaving of concurrently started typed passages, in the record order and the visible document. | `concurrent_typed_passages_nonInterleaved` (`Proofs/Interleaving/BackwardTyping.lean`) | structurally valid; successful replay; both passages are `TypedPassage`s; their first events are concurrent |
| 16 | Input-permutation independence: permuting the input event list does not change the result (state, tagged and plain document), including failure; transferred to every optimized executable. | `replayEgWalkerState_perm`, `replay_input_permutation`, `egWalkerReplay_input_permutation`; `replay{Opt,OptFast,OptMemo,Fast}State_input_permutation`, `replay{CompressedOnline,FullClearing,RepeatedClearing}_input_permutation` (`Proofs/Reorder/InputPermutation.lean`) | `G.Perm H` only for the basic replay and `replayOpt`; structurally valid `G` for the others (as their equivalence theorems require) |
| 17 | The merged document of a whole graph (not only each event's local history) has exactly the inserted, not-deleted elements, and one global order is respected by it and by every event's local document; also for any permutation of the input. | `merged_document_correct`, `merged_document_correct_of_perm` (`Proofs/Spec/MergedDocument.lean`) | structurally valid `G`; replay succeeds (for `_of_perm`: replay of a permutation `H` succeeds) |

**Counterexamples (kernel-checked, `[propext]`).**

* `tomb_states_differ`, `fullExample_states_differ`,
  `multiClearExample_states_differ`, `multiClearExample_differs_from_single`:
  full clearing changes the record list, so for 11–13 document equality is
  the right statement. State equality is false.
* `clearFail_hfut_not_hbase`, `clearFail_cleared_fails`: with `hfut` alone
  (without `hbase`), clearing fails although basic replay succeeds.
* `contig_document`: typed passages need not be contiguous.
* `ReachablePrepareLaw.lean`: the first, unrestricted prepare-count law is
  false. This led to `WalkInvariant`.

**Non-vacuity.** `NonVacuity.lean` gives a concurrent `ValidEventGraph`;
`concExample_hypotheses`, `fullExample_point` and `multiClearExample_points` /
`multiClearExample_count` show that the clearing theorems' hypotheses hold on
graphs with concurrent insertions after the clearing point(s).

### The repeated-clearing result in detail

* **Executable.** `replayRepeatedClearing G` runs the basic step
  `replayOneEvent` over `topologicalEvents G`. After every event `e` at
  position `k` with `criticalAfter G (sch.take k) e (sch.drop (k+1))`, it replaces
  the context by `clearCtx` (all tombstones and their deletion-log entries
  dropped).
* **Statement.** `repeatedClearing_document_eq (G) (hvalid : StructurallyValid G) :
  (replayRepeatedClearing G).map doc = (replayEgWalkerState G).map doc`, with
  `doc s = effectTaggedDocument s.items`.
* **Assumptions.** Only structural validity. The critical-version test is part
  of the executable, so it is not a hypothesis. Concurrent insertions and
  deletions between and after clearings are unrestricted.
* **Proof.** Invariant `RInv` (the one-time relation `FRel` relative to the
  latest clearing point), re-established at each critical version by
  `rclear_resetup`. See `PROOF_ARCHITECTURE.md` §9.

### Testing evidence (not proof)

These runs are evidence about the executables. They are **not** part of the
guarantees above. All were rerun for this audit, unless marked "recorded".
The reruns, and the checks in the verification summary, used a clean extraction
of the submission archive (`sh make_submission.sh`).

| Test | Command | Result |
| --- | --- | --- |
| Proof-obligation spot checks | `lake env lean --run validation/spec_check/SpecCheck.lean 3000 14` | 3,000 random graphs, 0 failures |
| History/tombstone clearing | `… validation/optimization/ClearingCheck.lean 400 14` | 1,557 critical prefixes, 0 mismatches |
| One-time full clearing | `… FullClearingCheck.lean 300 14 7` | 1,445 critical points (862 with concurrent later insertions), 0 mismatches |
| Repeated full clearing | `… RepeatedClearingCheck.lean 300 14 7` | 1,445 clearings; 261 graphs with ≥ 2 clearings (190 with later concurrent insertions); 0 mismatches |
| Non-interleaving | `… NonInterleavingCheck.lean 1000` | 0 interleavings; 366 non-contiguous passages (expected) |
| Reference comparison | `python3 validation/native_validation.py --timeout 300 --caps 180,400 C2` | C2, 180 and 398 events: basic and optimized (`optmemo`) match the TypeScript reference byte for byte |
| Reference comparison (recorded) | `validation/VALIDATION_README.md`, `validation/generated/native_results.json` | C2 up to 1,999 events and A2 up to 4,010 events (memoized closure); basic/optimized up to 398 (C2) and 380 (A2) events |

The randomized generators produce only valid edits, so the failure direction
of 11–13 is covered by the proofs (`cleared_none`, `repeatedClearing_none`) and
not by these tests.

### Limitations and scope

These are limits of the **model**, not unfinished proofs:

* The paper's placeholder / run-length state and B-tree internals are not
  modeled. Full clearing is proved for the list-based record model.
* The proofs concern the Lean executable, not the TypeScript or Rust
  implementations. Agreement with the TypeScript reference is tested on trace
  prefixes only.
* Non-interleaving is proved for typed forward/backward passages with
  concurrent first characters, not for arbitrary concurrent edits. Contiguity
  is false.
* Invariance under reordering of the *input list* is proved
  (`replay_input_permutation`, `Reorder/InputPermutation.lean`, no validity
  hypothesis; December 2026), as is invariance under the *replay order*
  (`order_independence`). Event delivery between replicas (networking,
  deduplication) is outside the model.
* The list-based executable is strongly superlinear, so full traces are not
  compared.

No proof obligation of the project's stated scope is open.

### Theorem statements

The cleanup branch changes **no** theorem statement, definition or proof: all
`.lean` changes relative to `db361a0` are comments, apart from extra
`#print axioms` lines in `validation/AxiomCheck.lean`. This was checked by
comparing comment-stripped sources.

### Proof-architecture refactor (merged into `main`)

The refactor reorganizes modules and moves declarations between modules. It
changes **no** theorem statement and **no** definition. Proof bodies are
unchanged, except that unused `simp` arguments were dropped and 5 `simpa`
calls were replaced by the `simp` call Lean suggests (batch 4).

* **How this was checked.** `tools/refactor/DepAnalysis.lean fingerprint`
  records, for every declaration of the `EgWalker` modules, its name, kind,
  type hash and (for definitions) body hash, with private names normalized so
  that a module move does not change them. `tools/refactor/fpcheck.py` compares
  this against a fresh `git archive` of `9dc1073`: all 2,055 user declarations
  are identical. Ignored are only Lean-generated matcher copies (regenerated in
  each module that unfolds a `match`; their contents all occur in the baseline)
  and the 6 helpers Lean generates for `ScanBlocks`'s `local notation` (their
  names embed the module path; their number is unchanged).
* **Verification** of the final tree (November 27, 2026, Lean 4.35.0), from a
  clean `.lake/build`, before the merge into `main`, again after it, and from
  a fresh extraction of the `make_submission.sh` archive:

| Check | Result |
| --- | --- |
| `lake build` | exit 0, 216 jobs, 11 warnings (unused hypotheses in theorem statements) |
| `lake build EgWalker`, `lake build egwalker-validate` | exit 0 |
| `lake exe egwalker` | exit 0, 21/21 checks pass |
| `lake env lean validation/AxiomCheck.lean` | exit 0; 70 theorems, only `propext`, `Classical.choice`, `Quot.sound` (`[propext]` for kernel-evaluated examples) |
| `sh verify_refactor.sh` | exit 0 |
| validation programs (`validation/spec_check`, `validation/optimization`, `ValidationDriver`) | 13/13 elaborate |
| `python3 validation/check_project.py`, `check_refactor.py`, `-m unittest discover -s validation -p 'test_*.py'` | all pass (9 unit tests) |
| `python3 tools/refactor/forbidden.py` (comments and strings stripped) | no `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern`, `unsafe`, `opaque` in 130 Lean files |
| `python3 tools/refactor/checklinks.py` | all Markdown links, anchors and quoted `Proofs/…` paths resolve |
| `python3 validation/native_validation.py --timeout 300 --caps 180,400 C2` | C2 at 180 and 398 events: basic and `optmemo` match the TypeScript reference byte for byte |

* **Structure.** Longest import chain 88 → 51 proof modules (90 → 53
  including the `Proofs` and `EgWalker` umbrella modules). 85 → 89 proof
  modules (4 new: `Basic/ListLemmas`, `Basic/EventIdLemmas`,
  `Basic/EventGraphLemmas`, `Replay/RecordedDeletionLog`). Module paths follow
  `PROOF_ARCHITECTURE.md`, appendix.

### Proof redesign (branch `claude/proof-redesign`, December 2026; not merged)

A second, mathematical refactor: one generic simulation theorem (`lockstep`,
`Proofs/Simulation/`) now carries every optimization equivalence; the
basic-replay facts after a critical version form the structure
`PostCritical`; duplicate lemmas apply one canonical proof; the three largest
modules are split; the tombstone executables live in `EgWalker/Tombstones.lean`.
Details and metrics: `ARCHITECTURE_ASSESSMENT.md`; the argument:
`PROOF_ARCHITECTURE.md` §6a.

* **No theorem statement and no definition changed.** Checked by
  `tools/refactor/fpdiff.py` against a fresh extraction of `2be069d`, with
  fingerprints that hash compiler-generated `match` auxiliaries by content:
  all baseline declarations are present with identical types and identical
  definition bodies (executables included), except 12 internal induction
  drivers and helpers superseded by the framework, each listed with its
  replacement in `tools/refactor/removed_internal.tsv`. The 70 theorems of the
  previous axiom check keep identical statements.
* **Axioms.** `validation/AxiomCheck.lean` now prints 84 theorems (the 70 and
  14 framework lemmas): only `propext`, `Classical.choice`, `Quot.sound`
  (`[propext]` for kernel-evaluated examples; `[propext, Quot.sound]` for four
  generic lemmas). The axiom report of the 70 is identical to the baseline's.
* **Behaviour.** `lake exe egwalker` output and the fixed-seed differential
  tests (`ClearingCheck`, `FullClearingCheck`, `RepeatedClearingCheck`,
  `RunCompressionCheck`, `NonInterleavingCheck`, `SpecCheck`) are byte-identical
  to the baseline's.
* **Full verification** of the final commit: see the table in
  `ARCHITECTURE_ASSESSMENT.md` and the final report.

---

## Part II — Historical proof log

The sections below are the chronological development log, preserved
unchanged except that headings are demoted one level. Statements such as
"remains open", "`sorry`" or "not proved" describe the state **at the time of
writing**. Every obligation they list was later either proved or refuted by a
counterexample (see Part I). Commit hashes before the GitHub upload refer to the
local history. For example, the local baseline `5ea0c79` corresponds to
`d4e0934` on GitHub. Some section dates are inconsistent with the order of
the sections (for example, "November 28/29" sections come before the
"Nov 26 evening" sessions). The order of the sections, not their dates,
reflects the actual sequence of work. File paths such as `Proofs/FullClearing.lean`
refer to the flat layout before the proof-architecture refactor; the module
now lives in a subdirectory (`Proofs/Clearing/FullClearing.lean`, see
`PROOF_ARCHITECTURE.md`, appendix).

## Correctness audit and remaining obligations (November 25, 2026)

This document describes the statements in the supplied source, **not** claims
that the refactored files have been compiled. The original repository was
reported by the user to have successfully built 116 jobs. The refactor must be
compiled independently.

### 1. Theorem classification

#### A. Completed proof bodies, without explicit extra *semantic* assumptions

The following are representative examples of theorem bodies that conclude
from ordinary function definitions or built-in structural hypotheses:

- `version_causally_closed`: a frontier-defined version is causally closed.
- `resolveDeletion_target_correct`: deletion target resolution uses a
  prepare-index lookup, including the out-of-bounds `none` case.
- `empty_unique_merge_ids`: empty merge items have distinct IDs.
- `retreat_advance_disjoint`: the scheduler cannot select the same event for
  retreat and advance.
- `transition_schedules_disjoint`: the scheduled event sets do not overlap.

**Qualification:** some other proved theorems are *conditional on successful
execution* (`f state = some result`) or valid source-state invariants. Such
hypotheses are useful and often unavoidable for an `Option`-valued executable,
but they are not a general proof that all valid inputs succeed.

#### B. Proved conditional lemmas with significant unproved premises

| Existing result | Premises not yet established in general |
| --- | --- |
| `changePrepareVersion_matches_target` | Universal per-event retreat and advance preservation laws, plus final schedule/version membership equivalence |
| `prepareForEvent_matches_parents` | The same transition laws and equivalence for the next event's parent history |
| `changePrepareVersion_combined_correctness` | Initial uniqueness/count invariant, successful execution, the transition laws and version equivalence |
| `replayOneEvent_preserves_origins_if_ready` | `ReplayInsertionReady` for the next event (a substantial invariant, not just an implementation detail) |
| `changedVersion_prepare_combined_invariants` | Full-history state, the universal transition laws, version equivalence, successful prepare |
| `scopedTransition_preserves_countInvariant` | Correct target count and, for other items, membership/record stability under the version change |
| `recordedRetreat_preserves_scoped_invariant` / `recordedAdvance_preserves_scoped_invariant` | Target's expected count under the changed version; unchanged insertion and unrelated deletion membership |
| `retreatAppliedDeletion_preserves_scoped_invariant` / `advanceAppliedDeletion_preserves_scoped_invariant` | Same local target-count and causal-membership conditions for actual executable event transitions |

The proofs do establish many *fragments* of those premises: transition
shapes, deletion target lookup, record preservation, allocation/provenance,
count arithmetic, and schedule event selection. They **do not** yet yield an
unconditional prepare-version preservation theorem for every valid replay.

#### C. Original main theorem with `sorry`

`EgWalker/Proofs/Correctness.lean` retains:

```lean
opaque egWalkerReplay : EventGraph → TaggedDocument

theorem egWalker_satisfies_strong_list_spec :
    StrongListSpec egWalkerReplay := by
  sorry
```

This is the **only source-level `sorry`** in the `.lean` project. It is not
the same as the real executable:

```lean
replayEgWalkerTagged : EventGraph → Option (List (EventId × Char))
```

Because `egWalkerReplay` is an unconstrained opaque constant with no
implementation equation, proving its specification would not, by itself,
prove anything about the executable algorithm. The desired bridge requires
a deliberate interface design, e.g. totalizing the Option-valued function on
invalid inputs while proving success for every `ValidEventGraph` history, or
restating the specification in a success-aware form. **This is a mathematical
modeling decision and has not been changed in the refactor.**

#### D. Missing results (not merely a missing tactical proof)

1. For each retreat/advance step, prove the prepare-count invariant changes
   exactly as the mathematical version changes, using the recorded deletion
   target, local update shape, and causal membership constraints.
2. Prove the full selected transition schedule reconstructs the intended
   parent version and that each step's intermediate version has the needed
   causal consistency. Available lemmas cover portions of this.
3. Close replay-prefix induction: fresh insertion IDs, target allocations,
   causal parent availability, valid indices, and prepare-count correctness
   must all be strong enough to propagate `ReplayInsertionReady`.
4. Establish that every valid graph has a **successful** baseline replay.
   The current executable is partial: it returns `none` on rejected cases.
5. Prove correct tagged insertion/deletion semantics for causal-local
   histories, and construct a **single strict, transitive, total ordering**
   of inserted identities that is respected by all local replay documents.
   The deterministic event scheduler does not by itself produce this order.
6. Relate the actual replay semantics to `StrongListSpec` and only then
   discharge the original top-level theorem (with an appropriate revised
   executable interface if approved).
7. No formal critical-version, safe state-discarding, or partial-replay
   optimization model or equivalence theorem exists in the supplied Lean
   sources. Those remain a separate second-stage development.

### 2. Shortest realistic dependency route

| Priority | Proof milestone | Existing components to use | Exit criterion |
| --- | --- | --- | --- |
| **P0** | Kernel-check the refactor | `verify_refactor.sh` | The new project builds and executable regression tests pass |
| **P1** | Close deletion retreat/advance *count and version* premises | `AppliedTransitionCounts`, `RecordedDeletionTransitions`, `ScopedCountInvariants`, `CountArithmetic`, `VersionTransitionLaws` | No unproved `htarget`, `hotherVersions`, or `hotherDeletions` at each valid deletion transition |
| **P2** | Cover insertion retreat/advance with the same invariant | `CountTransitionLaws`, `CountPreconditions`, `ExactTransitions`, insertion provenance | Both universal transition preservation obligations become derived results under reachable-state invariants |
| **P3** | Discharge schedule equivalence and per-step reachability | `Scheduling`, `VersionTransitionLaws`, `CausalSchedules`, `ReplayPrefix` | `changePrepareVersion_matches_target` is usable without externally supplied `hschedule`, `hretreat`, `hadvance` |
| **P4** | Lift to complete replay prefixes | `ReplayHistory`, `ReplayPrefix`, `CountBaseline`, `DeletionAndReplaySteps` | Reachable contexts preserve counts, origins, deletion history and valid next-event readiness |
| **P5** | Prove baseline output semantics and global list order | `InsertionIntegration`, `StrongListSpec`, `ReplayIdentity` | Executable output satisfies all three main specification conjuncts on valid graphs |
| **P6** | Bridge partial executable to top-level specification | `ReplayEngine`, `Correctness` | A meaningful executable strong-list theorem with no `sorry` or opaque gap |
| **P7** | Optimizations preserve baseline | New critical-version / clearing / partial-replay abstractions | Each optimized result agrees with basic replay on valid graph inputs |

**Highest-priority next mathematical lemma (P1):** Let `target` be the
insertion whose recorded deletion ID is being retreated/advanced. For the
single-event version change, prove (a) membership of every *other* insertion
ID is unchanged, (b) membership of every deletion record targeting a
*different* insertion is unchanged, (c) only the target's expected count
changes, by exactly one. The executable shape theorems already handle
preservation of other item records and the decrement/increment itself.

The missing link is **why the causal version switch changes exactly this
record's contribution**. That needs history/record provenance and the fact
that the version changes by one event with a unique ID. Once discharged,
`scopedTransition_preserves_countInvariant` can prove a whole-state result
without treating those conditions as external assumptions.

### 3. Potentially too-strong or circular assumptions

- **`ValidEventGraph replay graph` depends on the very replay being
  specified.** This is a reasonable inductive-style semantic condition in a
  paper specification, but defining an executable bridge requires careful
  handling of valid indices and `Option` failures. Avoid claiming
  well-formedness implies success without a separate proof.
- **Universal transition laws over arbitrary `MergeState`s** may be too
  strong: a state may contain a deletion record without an allocated target,
  or an inconsistent prepare count. Derive a reachable-state-specific theorem
  under explicit provenance, count, and event-history invariants rather than
  assuming impossible behaviors are well-defined.
- **`ReplayInsertionReady` is a hypothesis**, not a consequence of merely
  knowing insertion provenance. Its count and deletion-freshness components
  must be proved from a strengthened prefix invariant.
- **Origin-based order compatibility** must be established; treating
  scheduler order as the list-specification order would be an unjustified
  shortcut.
- **Existing `opaque` replay is not executable**. Do not simply use a proof
  of its theorem as evidence of the algorithm's correctness.

### 4. Suggested presentation explanation

The core invariant is:

> For every allocated insertion, its prepare count is zero if the insertion
> is absent from the current causal version; otherwise it is one for the
> insertion itself, plus one for each active deletion of that insertion.

Retreat/advance changes the **prepare** view (what the next author knew)
without undoing the **effect** view (what has already been merged). The
challenging proof is the induction showing that every causal-version change
updates those counts exactly. The local arithmetic is mostly present; the
remaining work is connecting it to causal membership and whole replay.

**Defensible status:** substantial kernel-checked results in the original
build, a source-level refactor awaiting a Lean build, conditional count
preservation for deletion transitions, and an unproved connection to the
strong list specification. Optimization correctness is not yet established.


### November 25/26 follow-on proof batch: atomic deletion changes

**Current verification state:** user-supplied Mac log confirms the original
consolidated refactor completed `lake build` (90 jobs), all 10 executable
regression scenarios, and 9 Python tests. **The additional Lean code in
`Proofs/AtomicDeletionVersion.lean` is a new candidate and has NOT yet been
Lean-compiled in the assistant environment.** Do not count its theorems as
verified until the user runs the included build.

This new proof layer introduces two *auxiliary invariants*, without changing
the event or replay model:

- `OnlyEventMembershipChanges`: a transition changes causal-version membership
  for at most one specific event ID. This must still be derived for every
  intermediate scheduler step.
- `UniqueRecordedDeletionIds`: the stored deletion table has unique deletion
  IDs. The base case, stability across prepare transitions, and preservation
  by successful `applyNewDeletion` are covered by new candidate lemmas.

The new theorems connect unique applied event IDs + insertion provenance to
the fact that no insertion item is the deletion event itself. They connect
unique recorded deletion IDs + the executable deletion target lookup to
uniqueness of that deletion's target. Thus they **derive** the two
`hotherVersions` and `hotherDeletions` premises of the scoped deletion
count-invariant for a single-event step.

#### Still required to finish the stronger result

1. Prove the single-event membership delta from each scheduler intermediate
   version (and maintain an explicit intermediate-version invariant).
2. Prove the *changed target* expected-count equation rather than passing
   `htarget` as a hypothesis. This needs the precise one-deletion contribution
   arithmetic and the old target count, plus stable causal target presence.
3. Lift deletion-ID uniqueness to entire reachable replay prefixes.
4. Cover insertion steps, then fold the invariant across a complete prepare
   transition, replay induction, executable-specification bridge, and
   optimization equivalence.

This is **partial progress** on P1, not a proof of baseline or optimization
correctness, and it does not remove the inherited `sorry`.


### Status update and roadmap (November 26, 2026)

Verified with `lake build` (110 jobs, Lean v4.35.0). The only `sorry` is still
the original `egWalker_satisfies_strong_list_spec` (about the opaque
placeholder). Every theorem below was checked with `#print axioms` and uses
only `propext`, `Classical.choice`, `Quot.sound`.

#### Newly machine-checked (unconditional unless stated)

| Result | Module | Meaning |
| --- | --- | --- |
| `reachableScheduledPrepareCountLaw_not_unconditionally_true` | `ReachablePrepareLaw` | The earlier obligation `ReachableScheduledPrepareCountLaw` is **false** as stated (it omits causal closure of the prepare version). Consequently `executable_replay_partial_soundness_of_reachable_laws` is vacuous on some graphs; it is superseded below. |
| `causalClosureIds_parent_closed`, `causalClosureIds_trans` | `ClosureSaturation` | The executable closure saturates within `graph.length` rounds. |
| `closed_prepare_count_law`, `closed_deletion_apply` | `ReachablePrepareLaw`, `ReplayWalkInvariant` | Corrected prepare law (A1) and deletion-apply law (A2). |
| `walkInvariant_of_replay`, `walk_prepare_count_law` | `ReplayWalkInvariant` | **(A)**: the prepare-count invariant holds at every step of every successful replay of a structurally valid graph. |
| `executable_replay_partial_soundness` | `ReplayWalkInvariant` | Unique output IDs + insertion origins + plain/tagged agreement, **without** law hypotheses. |
| `eventsBefore_eq_causalPast`, `inVersion_iff_mem_closure` | `InsertionPosition` | The specification's classical versions agree with the executable closure. |
| `executable_correct_insertion_position` | `InsertionPosition` | **`CorrectInsertionPosition`** for `replayEgWalkerTagged (localHistory graph e)` whenever that replay succeeds. |
| `replay_prefixGraph` | `SchedulePrefix` | **B1**: replaying a schedule-prefix graph equals the walk state after that prefix. |
| `prepare_reconstruction` | `RestrictionLaw` | **(A′), conditional on `RestrictionLaw`**: the prepare-visible document before each event equals the replay of its causal past. |

#### Added later on November 26 (all checked, standard axioms only)

| Result | Module | Meaning |
| --- | --- | --- |
| `prepare_succeeds` | `ReplaySuccess` | Unconditional: `prepareForEvent` never fails at a walk position of a structurally valid graph (all retreat/advance guards hold). |
| `walk_succeeds` | `ReplaySuccess` | Conditional on `RestrictionLaw`: `StructurallyValid` + `ValidIndices egWalkerReplayTotal` ⇒ the executable replay succeeds. So the `getD []` default is never used on graphs covered by the theorem. |
| `correctElements_of_replay` | `ConditionalSpec` | Conditional on `RestrictionLaw`: `CorrectElements` for every successful replay. |
| `respects_of_restriction` | `ConditionalSpec` | `RespectsListOrder` for any restriction of the full replay (order = position in the final record list). |
| **`egWalker_strong_list_spec_of_restriction`** | `ConditionalSpec` | **`RestrictionLaw → StrongListSpec egWalkerReplayTotal`.** |

#### Remaining obligations

1. **B2 = `RestrictionLaw`** (defined in `Proofs/RestrictionLaw.lean`; an
   explicit hypothesis, never an axiom). This is the convergence property of
   the YjsMod scan with the Fugue-style conditional right parent. Randomized
   testing (`validation/spec_check`, ≥ 3,000 graphs including redundant and
   duplicate parent lists, random closed subsets) found no counterexample.
   That is testing evidence only.
2. The original `egWalker_satisfies_strong_list_spec` (about `opaque
   egWalkerReplay`) still has its `sorry`. Once B2 is proved, the
   unconditional theorem for `egWalkerReplayTotal` follows immediately from
   `egWalker_strong_list_spec_of_restriction`. Connecting it to the opaque
   name is a one-line interface change that needs approval.
3. Non-vacuity, optional strengthening: the converse of `walk_succeeds`
   (successful replay ⇒ `ValidIndices`) and a concrete concurrent example
   proved `ValidEventGraph`.
4. Stage 2 optimizations: not started.

Non-interleaving is **excluded** from the required scope (student decision,
Nov 25); see `DESIGN_DECISIONS.md`.


### Status update (November 27, 2026): schedule independence and B2 reduction

All results below are checked by `lake build` (128 jobs) and print only
`propext, Classical.choice, Quot.sound` under `#print axioms`. The single
`sorry` is still the original `egWalker_satisfies_strong_list_spec`.

| Result | Module | Meaning |
| --- | --- | --- |
| `TopoOrder`, `topoOrder_of_schedule` | `TopoOrder` | Walk invariants hold along **any** topological order, not only the scheduler's. |
| `prepared_normal_form`, `step_equiv`, `fold_equiv` | `ScheduleIndependence` | A step depends only on the record cores (every field but counts) and the deletion-record *set*. |
| `swap_adjacent` | `SwapCommute` | Two adjacent events of two topological orders commute **unless both are insertions**. |
| `order_independence` | `OrderIndependence` | Given `AdjacentSwapLaw G`, any two topological orders of the same events replay to equivalent states. |
| `restriction_of_swap` | `RestrictedSpec` | `AdjacentSwapLaw X` ⇒ the restriction law for `X`. |
| **`egWalker_strong_list_spec_no_concurrent_insertions`** | `RestrictedSpec` | **Unconditional, restricted:** the strong list specification for every valid graph with no two concurrent insertions (concurrent deletions allowed). |
| **`egWalker_strong_list_spec_of_insertion_swap`** | `RestrictedSpec` | **`InsertionSwapLaw → StrongListSpec egWalkerReplayTotal`.** |

#### The remaining obligation, in its sharpest form

`InsertionSwapLaw`: in any valid graph, if two *insertions* `a b` are adjacent
in a topological order and `b a` is also topological, then replaying `a b`
and `b a` from the same state give the same record cores and deletion set.
This is exactly the CRDT commutativity of the YjsMod scan with the
Fugue-style conditional right parent.

**Candidate invariant (tested, not proved).** Interpret metadata as a tree: a
record with `rightParent = some r` is a left child of `r`; otherwise it is a
right child of its `originLeft` (or the root). Then every reachable record list
is the in-order traversal: left children, node, right children, siblings
ascending by `eventIdLess`. `validation/spec_check/TreeOrderCheck.lean`
confirms this on 19,355 intermediate states (random graphs, random
topological orders). The other three sibling-order variants fail, so the test
discriminates. The swap law would follow from "the scan inserts at the
tree-order position", by uniqueness of a sorted arrangement.

### Handoff (night of November 27, 2026)

**Newly proved tonight** (all `propext, Classical.choice, Quot.sound` only):

- `validIndices_of_replay`, `validEventGraph_iff_replay_succeeds` (`Proofs/NonVacuity.lean`):
  given `RestrictsBelow X`, `ValidEventGraph egWalkerReplayTotal X ↔ ∃ s, replayEgWalkerState X = some s`
  for structurally valid `X`. The `getD []` default therefore never affects
  graphs covered by the theorems.
- `concurrentNV_valid`, `concurrentNV_concurrent`: a concrete graph with two
  **concurrent insertions** plus a merging insertion is `ValidEventGraph`.
  The validity hypothesis is not vacuous on concurrent histories.
- Earlier the same day: `scanInsertionGap_siblings` (sibling integration),
  `egWalker_strong_list_spec_no_concurrent_insertions`,
  `egWalker_strong_list_spec_of_insertion_swap`.

**Status of the open laws.** `InsertionSwapLaw` is unproved. It implies
`RestrictionLaw` (`restrictionLaw_of_insertionSwapLaw`, proved), which implies
`StrongListSpec egWalkerReplayTotal` (proved). Both are hypotheses, never
axioms. The only `sorry` is still `egWalker_satisfies_strong_list_spec` (opaque
placeholder, unchanged).

**Done (B2 item 2):** `replay_origins_causal` / `originsCausal_prefix`
(`Proofs/OriginsCausal.lean`). In every successful replay (and along any
topological order), each record's `originLeft` and `rightParent` are causal
predecessors (`InVersion G e.parents`) of the record's insertion event. With
acyclicity, the tree interpretation of record metadata is well-founded.

**Next task (B2, nested case).** Subtree contiguity, then "the scan inserts at
the tree-traversal position", with `scanInsertionGap_siblings` as the base case.
Previous sketch for the (now proved) origin invariant: `originLeft = items[gap-1]`, which is prepare-visible
(count 1 ⇒ in the target version `W`). `rightParent` is the first record at/after
`gap` with count > 0 (⇒ in `W`). Prepare steps and deletions keep origins.
After that: subtree contiguity, then the "scan inserts at the tree-traversal
position" lemma, with `scanInsertionGap_siblings` as the base case.

### Status update (November 28, 2026): B2 reduced to one insertion step

All results below are checked by `lake build` (142 jobs) and print only
`propext, Classical.choice, Quot.sound`. The single `sorry` is still the
original opaque-placeholder theorem.

| Result | Module | Meaning |
| --- | --- | --- |
| `insertOrigins_invisible`, `applyNewInsertion_invisible` | `InsertMetadata` | Inserting a prepare-invisible record anywhere changes neither whether an insertion succeeds nor the new record's metadata. |
| `insertionSwapLaw_of_canonical` | `SwapFromCanonical` | `CanonicalOrderLaw → InsertionSwapLaw` (reachable record lists are determined by their record multiset). |
| `traverseC`, `traverseC_perm` | `TreeOrder` | The Fugue-tree in-order traversal of record cores; it depends only on the multiset of cores. |
| `canonical_of_traversal` | `TreeOrder` | `TraversalInvariant → CanonicalOrderLaw`. |
| `traversalInvariant_of_step` | `TraversalStep` | `InsertionTraversalStep → TraversalInvariant` (prepare/deletion steps preserve the traversal property, proved). |
| **`egWalker_strong_list_spec_of_insertion_step`** | `TraversalStep` | **`InsertionTraversalStep → StrongListSpec egWalkerReplayTotal`.** |

Chain: `InsertionTraversalStep → TraversalInvariant → CanonicalOrderLaw →
InsertionSwapLaw → RestrictionLaw → StrongListSpec egWalkerReplayTotal`; every
arrow is proved. `TraversalInvariant`, with the exact Lean definition, holds on
18,627 reachable states (`validation/spec_check/TraversalInvariantCheck.lean`).
That is testing, not proof.

#### The one remaining obligation: `InsertionTraversalStep`

If a reachable record list `L` equals its traversal `traverseC`, then after
one executable insertion `L.insertIdx (scanInsertionGap S n gap) n` it still
does. Subtree contiguity is definitional here: `traverseC` concatenates
the children's blocks. The content is "the scan stops at the traversal position".

Proof plan, with `l` = the prepare-visible record before the gap and `p` = the
first prepare-present record after it:
1. Records strictly between `l` and `p` have count 0 (concurrent), by the
   definition of `p`.
2. Case `n.rightParent = some p` (so `p.originLeft = l`): `n` is a left child of `p`
   and must go among `p`'s left children by ID. Those children and their
   subtrees are exactly the records between `l` and `p` whose `originLeft` is `l`
   or a descendant. The scan conditions `otherLeft == left ∧ otherRight == right`
   identify siblings, and `scanInsertionGap_siblings` is the flat case.
3. Case `n` is a right child of `l`: it goes among `l`'s right children by ID.
   Records with `otherLeft < left` are outside `l`'s subtree, so the scan
   stops. Records with `otherLeft > left` are inside a smaller sibling's subtree
   and are skipped (the `scanning` flag is unchanged, the destination advances).
4. Needed traversal lemmas: (a) the position of a record's `originLeft`
   precedes it, and the position of its `rightParent` follows it;
   (b) the leftmost record of `T(c)` for a left child chain shares `originLeft`
   with `c` (by the conditional right-parent rule); (c) the `rightAnchorPosition`
   comparison `otherRight < right` holds exactly when `other` is in a subtree that must
   be skipped.

Estimated effort: several days. Steps 2–4 are the YjsMod ≡ Fugue
correspondence, not known to be formally proved elsewhere.

### Status update (November 28, 2026, later): B2 closed; unconditional strong list specification

`InsertionTraversalStep` is now **proved** (`insertionTraversalStep_holds`), so
the whole chain is unconditional:

`InsertionTraversalStep → TraversalInvariant → CanonicalOrderLaw → InsertionSwapLaw → RestrictionLaw → StrongListSpec egWalkerReplayTotal`

**`egWalker_strong_list_spec : StrongListSpec egWalkerReplayTotal`**
(`Proofs/InsertionTraversal.lean`). `#print axioms`: `propext, Classical.choice,
Quot.sound`. `StrongListSpec` and the executable are unchanged. The `getD []`
default never applies on valid graphs (`validEventGraph_iff_replay_succeeds`).
`lake build` passes (158 jobs) and `lake exe egwalker` passes all regression
checks. The only `sorry` is still the original opaque-placeholder theorem
`egWalker_satisfies_strong_list_spec` (Correctness.lean:42), which was not
modified.

New modules, in import order:

| Module | Main results |
| --- | --- |
| `ScanBlocks` | `scanInsertionGap_blocks`. This is a pure lemma about the executable scan: it skips whole subtree-shaped *skip blocks* and stops at a *stop block*, a present record, a record anchored left of the gap, or the end. It generalizes `scan_loop_siblings` to nested subtrees. |
| `TreeStructure` | `traverse_stable` and `S_eq` (fuel stability given a rank, and the subtree equation). `ol_in_subtree`: a record's `originLeft` is the subtree root's or occurs earlier in the subtree. `rp_in_subtree`, `head_ol`, `context_lemma` (what precedes and follows `S(x)`), and `spine_lemma` (the nested right-parent spine). |
| `TreeInsert` | `treeOK_insert`, `traverse_unchanged`, `replacement` (adding a leaf changes only its parent's subtree), and `subT_Q_left`/`subT_Q_right` (the new leaf sits among its siblings by ID). |
| `ReachableTree` | `keys_prefix`: in reachable states, origins are record IDs and a right parent shares the child's `originLeft`. Also `origins_earlier` (origins precede the record in the schedule) and `treeOK_of` (the causal rank). |
| `ScanTree` | `block_shape`: every invisible subtree after the gap is a scan block. |
| `InsertionStep`, `InsertionCases` | `left_context`, and `caseA` (left child of the right parent) and `caseB` (right child of the left origin). In both, the scan result equals the traversal position. |
| `InsertionTraversal` | `insertionTraversalStep_holds`, `egWalker_strong_list_spec`. |

Key mathematical facts used, beyond the earlier invariants:

1. A left child's `originLeft` equals its right parent's `originLeft`, by the
   conditional right-parent rule.
2. Origins are causal predecessors, so they appear earlier in the schedule;
   this rank makes the tree well-founded.
3. The prepare version is closed under `originLeft`.

Case B uses fact 3 to show that the region scanned past `l`'s right children is
prepare-invisible.

**Remaining (needs approval):** the opaque `egWalkerReplay` in Correctness.lean
is not connected to the executable. Replacing it with
`def egWalkerReplay := egWalkerReplayTotal` would turn
`egWalker_satisfies_strong_list_spec` into `egWalker_strong_list_spec`. That changes a
main-theorem definition, so it has not been done.

### Final status (November 28, 2026): main theorem proved, no `sorry`

With the student's approval, the opaque placeholder in `Proofs/Correctness.lean`
was replaced by the executable:

```lean
def egWalkerReplay : EventGraph → TaggedDocument := egWalkerReplayTotal

theorem egWalker_satisfies_strong_list_spec : StrongListSpec egWalkerReplay :=
  egWalker_strong_list_spec
```

Before the change, a repository search confirmed that only `Correctness.lean`
referred to `egWalkerReplay`. No theorem depended on its opacity. The statement
of `egWalker_satisfies_strong_list_spec` and `StrongListSpec` are unchanged.

New corollaries in `Correctness.lean`:

- `restrictionLaw_holds : RestrictionLaw`, now unconditional.
- `restrictsBelow_of_valid`.
- `egWalkerReplay_valid_iff_succeeds`: for a structurally valid `X`,
  `ValidEventGraph egWalkerReplay X ↔ ∃ s, replayEgWalkerState X = some s`.
  The `[]` default in the totalized replay therefore never applies to the
  graphs the specification quantifies over.

Verification:

- `lake build`: 158 jobs, no `declaration uses sorry` warning.
- `#print axioms` on `egWalker_satisfies_strong_list_spec`,
  `egWalker_strong_list_spec`, `egWalkerReplay_valid_iff_succeeds`,
  `restrictionLaw_holds` and `executable_correct_insertion_position`:
  `[propext, Classical.choice, Quot.sound]`.
- A token-level search of `EgWalker/`, `Main.lean` and `validation/` finds no
  `sorry`, `admit` or `axiom` declaration. The remaining textual matches are
  prose in doc comments.
- `lake exe egwalker`: all 10 regression checks pass.

Out of scope or not yet done: Stage 2 optimizations (not formalized),
non-interleaving (excluded), and a full-trace C2 comparison (only prefixes have
been compared; see `validation/VALIDATION_README.md`).

### Final development phase (November 29, 2026): optimizations and non-interleaving

All results are machine-checked. `#print axioms` gives `propext, Classical.choice,
Quot.sound`. The full `lake build` (166 jobs) has no `sorry`.

#### Optimizations

| Result | Module | Status |
| --- | --- | --- |
| `criticalAfter`, `optWalk`, `replayOptState`/`replayOpt` | `EgWalker/Optimized.lean` | executable |
| **`optimized_replay_eq : replayOptState G = replayEgWalkerState G`** (every `G`) | `Proofs/OptimizedEquiv.lean` | **proved** |
| **`egWalkerOpt_satisfies_strong_list_spec`** | `Proofs/OptimizedEquiv.lean` | **proved** |
| **`partial_replay`** (resume from the checkpoint after any topological prefix) | `Proofs/PartialReplay.lean` | **proved** |
| `adjacentSwapLaw_holds` (unconditional) | `Proofs/PartialReplay.lean` | proved |
| `clearTombstones` (the paper's tombstone/placeholder clearing) | `EgWalker/Optimized.lean` | **tested only** |

Key invariant for history clearing (`OptRel`):

- the merge states are equal;
- the optimized `recent` and `version` are the basic `applied` and
  `prepareVersion` without the forgotten IDs `base`;
- `base` lies in the current prepare version and in every later parent version.

The retreat and advance plans then coincide (`retreat_plan_eq`, `advance_plan_eq`).

**Open: tombstone clearing.** `validation/optimization/ClearingCheck.lean` covers
1,557 critical prefixes with 0 mismatches. It tests three variants: keep all
records, drop tombstones, and drop tombstones while also erasing the metadata
of the remaining records. Clearing at non-critical points is detected, with 321
and 354 mismatches. The proof obstacle is precise: after a tombstone `d` is
removed, a later insertion whose basic `rightParent` is `d` gets a different
`rightParent` (the next present record, or none). So the states are not equal,
and a simulation up to `rightParent` metadata is needed. The randomized check
suggests that, after a critical version, old records only serve as fixed gap
boundaries.

#### Non-interleaving (`Proofs/NonInterleaving.lean`)

The property follows the Fugue paper (Weidner, Gentle and Kleppmann). Two
concurrently typed passages should not interleave.

- `NonInterleaved order A B`: restricted to `A ∪ B`, the order is
  `A`-part then `B`-part, or the reverse.
- `subtree_comparable`, `subtrees_nonInterleaved`: Fugue subtrees are nested
  or disjoint, and incomparable ones are not interleaved.
- `subtree_ancestor_causal`: tree ancestors are causal predecessors.
- **`concurrent_subtrees_nonInterleaved`**: any characters inside the subtrees
  of two *concurrent* insertions are not interleaved in the final order.
- **`concurrent_passages_nonInterleaved`**: concurrent passages that are
  `TreeChain`s (each character's tree parent is its predecessor) are not
  interleaved, in the global order **and** in the visible document after
  deletions.

**Open: typing ⇒ tree chain.** That an event-level forward passage
(`b.parents = [a]`, `b` inserts at `index(a)+1`) or backward passage (`b`
inserts at `index(a)`) produces a tree chain is **tested, not proved**:
1,000 adversarial trials, 0 failures. A proof needs three facts:

1. `prepare_reconstruction` to locate `a` in `b`'s prepared document;
2. the causal argument that no present record has `originLeft = a`;
3. persistence of record metadata to the final state.

Contiguity, where no other character lies between a passage's characters, is
**false**: later edits insert inside passages. The check counts 366 such cases
out of 1,000.

#### Organization

No module was moved or deleted. Changes in this phase:

- `keys_prefix` and `origins_earlier` were generalized (`keys_all`,
  `origins_earlier_gen`), with their old statements kept;
- the documentation was rewritten.

A DAG restructuring of the linear proof chain is proposed but needs approval.

#### Efficient detection and bounded reference validation

Critical-version detection, as first implemented (`criticalAfter`), recomputed
the causal past of every later event at every step. It was too slow: more than
10 minutes for 180 events.

- `criticalAfterFast` tests only whether the last event is in every later
  event's causal past.
- **`criticalAfterFast_eq`**: the two tests are equal when parents are valid
  and the event is in the graph (transitivity, `causalClosureIds_trans`).
- **`optimized_fast_eq`**: `optWalkFast` agrees with `optWalk`, so
  `replayOptFastState = replayEgWalkerState` on structurally valid graphs.
- **`optimized_memo_eq`**: `optWalkMemo` precomputes parent versions, and
  `replayOptMemoState = replayEgWalkerState` on structurally valid graphs.

The all-graphs theorem `optimized_replay_eq` for the original detection is
unchanged. All three theorems print `propext, Classical.choice, Quot.sound`.

Reference validation now uses a compiled driver (`egwalker-validate`) under a
300 s limit per run:

- **C2:** byte-for-byte match up to 398 events (83 transactions);
- **A2:** byte-for-byte match up to 380 events (its first transaction);
- both for basic and for optimized replay.

Larger prefixes exceed the limit: C2 at 596 events, A2 at 989. S1 (one
779,334-event transaction) and A1 (first transaction 30,126 events) have no
transaction boundary within reach. Details are in `validation/VALIDATION_README.md`.

### Handoff roadmap (end of session, Nov 29, 2026)

#### Next session: tombstone-clearing equivalence

**What clearing changes.** At a critical version `V`, `clearTombstones` removes
every effect-invisible record, all of which are old (in `V`). It also removes
the deletion-log entries that target those records. This affects four things:

- the record positions of all later records shift;
- `recordIndexOfId`, and with it `leftAnchorPosition` and `rightAnchorPosition`, change;
- the counts of the remaining records stay the same;
- a later insertion whose basic `rightParent` is an old tombstone `d` gets a
  different `rightParent`: the next present record if its `originLeft`
  matches, else `none`.

**Why state equality is too strong.** Record metadata, not only positions,
differs between the two runs. The relation must hold *up to* this metadata.

**Evidence.** `validation/optimization/ClearingCheck.lean` matches on 1,557
critical prefixes. This holds even when the surviving old records' metadata is
erased (the `reset` variant). That suggests old records serve only as fixed
boundaries.

**Invariants, in dependency order:**

1. *Old records are always present.* Every record in `V` has count > 0 in
   every later prepare version (`WalkInvariant` with `V ⊆` later versions).
   So the scan stops at an old record and never reads its metadata, because
   the scan reads `originLeft`/`rightParent` only for count-0 records.
2. *Scanned records are new.* A count-0 record at a later step was inserted
   after `V`.
3. *No new record directly follows an old tombstone* (a key new lemma, an
   invariant of the post-`V` walk). Between an old tombstone `d` and the next
   old record there is no new record. Reason: a new record is placed before
   the first present record after its gap, and `d` is present for every
   later event.
4. *Gap correspondence.* `prepareGapIndex` selects the same left record in the
   basic and the cleared state; tombstones are prepare-invisible.
5. *Scan correspondence.* Let `φ` map an old tombstone to the next
   non-tombstone record. Map positions by removing tombstones, and
   right parents by `φ`. The scan comparisons (`otherLeft < left`, `==`,
   `otherRight < right`, `==`) must agree; invariant 3 is what makes the
   affected comparisons agree. Then both scans return corresponding
   destinations.
6. *Deletion correspondence.* Deletions resolve the same target, because
   targets are prepare-visible.
7. *Simulation relation `R(B, C)`.* `C.items` is `B.items` with old tombstones
   removed, and with right parents related by `φ`. Every step preserves `R`,
   and `effectTaggedDocument` is equal under `R` (tombstones are
   effect-invisible).
8. *Executable and theorem.* `optWalkTomb` (`optWalkMemo` + `clearTombstones`
   at critical versions); theorem `replayOptTomb G = replayEgWalker G` on
   structurally valid graphs.

**Smallest first step.** Prove invariant 3 for the basic replay after a
critical prefix. It uses the scan's stop-at-present behaviour (`loop_stops`
in `ScanBlocks.lean`) and `WalkInvariant`.

**Alternative route.** Show that the cleared record list is the Fugue-tree
traversal of a tree in which old visible records are chained in order. Then
reuse `TraversalInvariant`-style arguments. This may avoid invariant 5's
comparison-by-comparison analysis.

#### Still open: typed passages are tree chains (non-interleaving)

Let `b.parents = [a.id]`, with `a` inserting at `i`.

- **Forward step** (`b` at `i+1`). In `b`'s prepared state the prepare-visible
  document is the replay of `a`'s local history (`prepare_reconstruction`). In
  it, `a` is at index `i` (`executable_correct_insertion_position`), so the gap
  is just after `a`'s record and `originLeft b = a`.
  `rightParent b = none`: a present record `p` with `originLeft p = a` would be
  in `a`'s past and have `a` in its past, which contradicts the causal rank.
  So `b` is a right child of `a`.
- **Backward step** (`b` at `i`). The records between `originLeft a` and `a`
  have count 0, because they were skipped by `a`'s scan and are not in
  `b`'s version. So `rightParent b = a`, and `b` is a left child of `a`.

Also needed in both cases: record metadata persists to the final state.
Together these turn `concurrent_passages_nonInterleaved` into an event-level
theorem. Randomized evidence: 1,000 trials, 0 non-chain passages.

#### Other remaining items

- The optional DAG restructuring of the proof chain needs approval.
- Full-length trace validation is out of reach for the list-based executable.

### Autonomous session (Thanksgiving evening, Nov 26, 2026)

All new results are machine-checked. `#print axioms` gives `propext,
Classical.choice, Quot.sound`; the counterexample module gives `propext` only. No
`sorry`, `admit` or custom axiom.

#### Non-interleaving for typed passages: done

| Result | Module |
| --- | --- |
| `same_doc_of_same_ids` (closed sub-histories with the same events replay to the same document) | `Proofs/ForwardTyping.lean` |
| **`forward_step_record`**: `b.parents = [a]` and `b` inserts at `index(a)+1`, so `b` is a right child of `a` | `Proofs/ForwardTyping.lean` |
| `keys_persist` (record metadata persists through replay), `forwardPassage_treeChain`, `concurrent_forward_passages_nonInterleaved` | `Proofs/ForwardTyping.lean` |
| `scan_le_present`, `ids_sublist_persist`, `past_doc_prefix` | `Proofs/BackwardTyping.lean` |
| **`backward_step_record`**: `b.parents = [a]` and `b` inserts at `index(a)`, so `rightParent b = a` | `Proofs/BackwardTyping.lean` |
| `typedPassage_treeChain`, **`concurrent_typed_passages_nonInterleaved`** | `Proofs/BackwardTyping.lean` |

The final theorem: two typed passages (each step forward or backward) whose
*first* characters are concurrent are not interleaved, both in the global
record order and in the visible document. Contiguity is not claimed; it is
false.

#### Tombstone clearing

1. **Counterexample** (`Proofs/TombstoneCounterexample.lean`, checked by
   kernel evaluation): with plain clearing (`clearTombstones`), the new
   record's `rightParent` is the tombstone in the basic replay but `none` after
   clearing (`tomb_states_differ`), although the documents agree
   (`tomb_documents_agree`). So literal state equality is false.
2. **Empirical invariants** (`validation/optimization/TombstoneInvariantCheck.lean`,
   `AdjustedClearingCheck.lean`, `RunCompressionCheck.lean`), all over random
   critical prefixes:
   - new records never have an old tombstone as `originLeft`;
   - the record after an old tombstone is old;
   - a new record with an old parent has no old sibling;
   - metadata-adjusting full clearing keeps the record order identical.
3. **Proved: tombstone-run compression** (`Proofs/TombstoneCompression.lean`,
   `Proofs/TombstoneCompressionReplay.lean`).

   **What it does.** At a critical version, it removes every tombstone whose
   predecessor is also a tombstone, keeping the first of each run.

   **Main results:**
   - **`compressed_replay_eq`**: the compressed replay state equals the basic
     final state with those records removed;
   - **`compressed_document_eq`** and **`compressed_document_eq_of_critical`**:
     the document is preserved, the latter at a version detected by
     `criticalAfter`.

   **Proof structure.** Record removal commutes with:
   - each prepare operation;
   - prepare-gap lookup;
   - record lookup and anchors, via a strictly monotone reindexing `sig`;
   - the insertion scan (`loop_dropIds`);
   - insertion and deletion.

   `PostInv` is the invariant:
   - every removed record is preceded by an old tombstone;
   - new records' anchors are never removed records;
   - deletions after the critical version never target old tombstones.

   `postInv_step` preserves it. It uses `scan_dest`: the destination is the
   gap, or lies directly after a record with prepare count 0.

#### Open: full tombstone clearing

Removing the *first* tombstone `d₁` of a run as well changes the first present
record after a gap, and therefore `rightParent`. The empirical relation is:
- the record order is identical;
- `rightParent_C = ψ(rightParent_B)`, where `ψ` maps `d₁` to the next kept
  record, or to `none` for a trailing run.

The proof obstacle is precise. For a trailing run, `ψ(d₁) = none` gives the
same anchor value as the end of the list. So a comparison `otherRight < right`
can differ between the two runs, and harmlessness then needs the gap-root
argument: a new record with an old tree parent has no old siblings. Reusing
`loop_dropIds` would require replacing the equality-of-comparisons hypothesis
by this weaker, tree-level fact.

#### Later the same evening (machine-checked unless stated otherwise)

* **`fast_replay_eq`** (`Proofs/FastReplayEquiv.lean`): the memoized-closure
  executable `replayFastState` (`EgWalker/FastReplay.lean`) equals
  `replayEgWalkerState` on every structurally valid graph. The proof:
  - the basic step is a step with target `parentVersionIds G e`;
  - steps with membership-equal targets give related contexts;
  - the memoized table has the members of `parentVersionIds`
    (`closureTable_verEq`, via the one-step unfolding `closure_unfold`).

  It is about 28× faster (C2 398 events: 1.2 s versus 34.6 s). The basic
  algorithm and its proof are unchanged.
* **`tomb_successor_old`** (`Proofs/TombstoneCompressionReplay.lean`): at a
  critical version, in the final basic state every record directly after an
  old tombstone is old. This is the "no new record directly follows an old
  tombstone" lemma, proved by step preservation (`tombSucc_step`) and a
  fold (`tombSucc_fold`). `critical_setup` factors out the critical-prefix
  facts. `compressed_replay_eq` now uses it; its statement is unchanged.

#### Open: full tombstone clearing, refined

From `tomb_successor_old`, clearing all old tombstones leaves each scan's
region unchanged. The region is the prepare-invisible records between the gap
and the first present record `p`: if `p` is an old tombstone, the records
after it up to the next old record `r` are all old tombstones.

The difference is the conditional right parent:
- the basic replay tests `p.originLeft == L`;
- the cleared replay tests `r.originLeft == L` (and gives `none` for a
  trailing run).

The obvious simulation maps right parent `p` to `r` and needs these two
tests to agree (C1). **C1 is false.**
`validation/optimization/ClearingC1Check.lean` (testing, not proof), over
1,473 random critical prefixes:
- 718 insertions had an old tombstone as their first present record
  (412 of them in trailing runs);
- 228 violated C1;
- 47 of those had a same-origin candidate that the scan compares against.

The documents still agree in all of these runs. So a proof of full clearing
cannot use a static metadata map. It needs a tree-level argument: either that
the differing right parent never changes a scan decision, or a document-level
simulation through the Fugue tree (`TraversalInvariant`). This remains open.

#### Online compression and specification transfer (machine-checked)

* **`online_replay_eq`, `online_document_eq`** (`Proofs/TombstoneOnline.lean`).
  `replayCompressedOnline` compresses tombstone runs after *every* critical
  version (detected by `criticalAfter`). On every structurally valid graph:
  - its state is the basic final state with a set `R` of records removed;
  - every removed record is a tombstone;
  - so the documents agree.

  The invariant `OnlineInv` keeps `R` safe relative to the latest critical
  prefix. `online_resetup` revalidates `R ++ R₂` at each new critical version.
  `R₂` is computed from the already compressed list. Records directly before
  an `R₂` record in the full list are tombstones, either the compressed
  predecessor or a record removed earlier.
* **`strongListSpec_of_agree`** (`Proofs/SpecTransfer.lean`): the
  specification evaluates the replay only on structurally valid graphs
  (`eventsBefore_structurallyValid`, `localHistory_valid`). So replays that
  agree on structurally valid graphs satisfy it together. Corollaries:
  - `egWalkerFast_satisfies_strong_list_spec`;
  - `egWalkerOptMemo_satisfies_strong_list_spec`;
  - `egWalkerOnline_satisfies_strong_list_spec`.
* `contig_document` (`Proofs/ContiguityCounterexample.lean`, kernel
  evaluation): two concurrent typed passages, plus a later insertion inside
  one of them. Non-interleaving still holds, but contiguity does not.
* **Validation** (testing, not proof). The memoized-closure executable matches
  the reference byte-for-byte on:
  - C2 up to 1,999 events (444 transactions);
  - A2 up to 4,010 events.

  The 5-minute limit was reached at 4,998 (C2) and 9,966 (A2) events.

#### End of session (Nov 26, 21:10 PST)

* **Full-clearing counterexample search** (testing, not proof):
  `ClearingCheck.lean 1500 20 <seed>` with four new seeds tested 31,021
  critical prefixes, with 0 document mismatches for the keep, tomb and reset
  variants. No counterexample to document preservation under full clearing
  has been found.
* **Fresh-clone build:** `.lake` was deleted in a fresh clone, then
  `lake build`, `lake exe egwalker` and `lake build egwalker-validate` were
  run; all succeeded.
* **Not started:** full clearing for histories that are sequential after the
  clearing point. Proof idea: every record stays present, so the scan never
  reads `rightParent`. Use the relation "erase `rightParent`, then
  `dropIds T`".

**Friday next steps.**
1. Sequential-case full clearing, by the route above.
2. General full clearing needs a tree-level harmlessness argument.
   - C1 is false.
   - The originLeft-resolved variant leaves 3 non-trailing violations;
     trailing runs are the main obstacle.
3. Optional: a DAG restructuring of the import chain.

### Session of Nov 26 evening (continued): sequential full clearing (machine-checked)

`Proofs/SequentialClearing.lean`. **`cleared_document_eq_sequential`**:
- **Hypotheses:**
  - `hbase`: after `k` scheduled events, the prepare version contains all of
    them;
  - `hseq`: every later event's parent version contains every earlier
    scheduled event.
- **Conclusion:** if the basic replay succeeds with state `s`, then the
  full-clearing replay `replayClearedAt G k`, which drops every tombstone,
  succeeds with the same visible tagged document.

`cleared_document_eq_of_sequentialFrom` restates this with the executable
test `sequentialFrom G sch (k - 1) = true`. `tombExample_sequentialFrom`
shows the hypothesis holds for `tombExample`, where the cleared and basic
states provably differ (`tomb_states_differ`).

Proof structure:
1. `prepareForEvent_id`: in a sequential continuation the old and new prepare
   versions both contain every applied event, so retreat/advance is the
   identity. This holds for the basic and the cleared context alike.
2. Every record is present in every prepare state, so the scan stops at once
   (`scan_trivial`) and never reads `rightParent`.
3. `applyNewInsertion_congr` and `applyNewDeletion_congr`: states equal up to
   `rightParent` (`eraseRPs`) give results equal up to `rightParent`.
4. `applyNewInsertion_dropAll`: inserting into the basic state commutes with
   removing old tombstones, up to `rightParent`. Old tombstones are
   prepare-invisible, so the gap is reindexed by `sig`.
5. Simulation relation `SeqRel`: the cleared items equal `dropIds T` of the
   basic items up to `rightParent`; same `applied` and `prepareVersion`; the
   cleared deletion log names only applied deletions. It is preserved by
   `seq_step` and lifted by `seq_fold`.
6. Removed records are tombstones (`tomb_invisible`), so the documents agree.

**Open: concurrent continuations.**
- In a concurrent continuation, records can be absent from a prepare state,
  and then the scan does read `rightParent`.
- The known obstacles are C1, which is false, and trailing tombstone runs.
- One feasible next step generalizes the hypothesis to "no two post-critical
  *insertions* are concurrent"; concurrent deletions would be allowed. Every
  insertion's prepare state would still contain every applied insertion, so
  the scan stays trivial. Retreat/advance would then need to commute with
  removal up to `rightParent`.

#### Full clearing with concurrent deletions (machine-checked)

`Proofs/InsertSequentialClearing.lean`. **`cleared_document_eq_insertOrdered`**:
- **Hypotheses:**
  - the clearing point is a full critical version (`hbase`, `hfut`);
  - every post-critical insertion has every earlier scheduled insertion in
    its causal past (`hins`). Deletions may be concurrent with anything.
- **Conclusion:** if the basic replay succeeds, `replayClearedAt G k`
  succeeds with the same visible tagged document.

This strictly generalizes the sequential theorem:
- `concExample_hypotheses` is a concurrent example satisfying the
  hypotheses but not the sequential one;
- `concExample_states_differ`: there the cleared and basic states differ.

`cleared_document_eq_of_insertOrderedFrom` states the result with executable
tests (`criticalAfter`, `insertOrderedFrom`).

New proof ingredients:
- `countOp`: the four retreat/advance item operations, as one count update;
- `LRel`: equality up to `rightParent`, with deletion logs agreeing on every
  post-critical deletion id;
- `changePrepareVersion_rel`: retreat/advance preserves `LRel`. It is combined
  with `changePrepareVersion_dropState` (`prepare_dropAll`; `SafeFor` from
  `delT`);
- every insertion's prepare state still contains every record, so the scan is
  trivial.

#### Corrections and new testing

* **Correction.** The earlier "31,021 prefixes, 0 mismatches" result was for
  `ClearingCheck`'s own clearing variant, which first moves the prepare state
  to the full version. It was not for the executable `replayClearedAt`.
* **`replayClearedAt` needs a full critical version.**
  `clearFail_hfut_not_hbase` and `clearFail_cleared_fails` (kernel
  evaluation): if every later event has the whole prefix in its past, but the
  prepare version at the clearing point does not contain it, then full
  clearing fails although the basic replay succeeds. All theorems assume
  `hbase`, and `criticalAfter` checks it.
* **`ClearingRelationCheck.lean`** (testing, not proof). It ran basic and
  cleared replays side by side at true critical versions, over 1,249
  prefixes, 6,918 steps and 1,181 non-trivial insertion scans:
  - `replayClearedAt` never failed and no document differed;
  - the relation "cleared items = basic items without old tombstones, up to
    `rightParent`" held at **every** step.

  With only the future condition (`hfut-only`), 97 of 1,509 prefixes fail.

**Remaining obligation for general full clearing (concurrent insertions).**
One scan lemma. Let a prepared state `P` and a cleared state `C` agree up to
`rightParent` after removing the old tombstones `T`, and let new records `n_P`
and `n_C` (which may differ in `rightParent`) be inserted at the same gap.
Then `scanInsertionGap C n_C (sig g)` = `sig (scanInsertionGap P n_P g)`.
Everything else (prepare, deletions, the fold, the document) is already
proved, in the form `gstep` uses. The tests above support the lemma.
C1 is false, so its proof cannot compare right anchors pointwise. It needs
the Fugue-tree argument.

### Session of Nov 26 (late): unrestricted full clearing (machine-checked)

Branch `full-clearing-concurrent`. The baseline `5ea0c79` and all earlier
theorem statements are unchanged. No `sorry`, `admit` or custom axiom. Every
new theorem shows `propext, Classical.choice, Quot.sound`; the kernel-checked
examples show `propext` only.

#### Results

* **`cleared_document_eq`** (`Proofs/FullClearing.lean`).
  - Hypotheses: the clearing point `k` is a full critical version (`hbase`,
    `hfut`, the same as in `cleared_document_eq_insertOrdered`). There is **no
    restriction** on later insertions or deletions.
  - Conclusion: whenever the basic replay succeeds, `replayClearedAt G k`
    succeeds with the same visible tagged document.
* **`cleared_none`**: if the basic replay fails, so does `replayClearedAt G k`.
  It uses a reverse simulation (`fstep_rev`, `ffold_rev`).
  **`cleared_document_eq'`** combines both as an equality of `Option` documents.
* **`fullClearing_document_eq`** and
  **`egWalkerFullClearing_satisfies_strong_list_spec`**
  (`Proofs/FullClearingSpec.lean`). The executable `replayFullClearing`
  clears every tombstone at the last position detected by `criticalAfter`, or
  nowhere if there is none.
* Kernel-checked examples:
  - `fullExample_point`: two concurrent insertions after the clearing point,
    so `insertOrderedFrom` is false;
  - `fullExample_states_differ`: the right parents differ (old tombstone in
    the basic replay, `none` after clearing);
  - `fullExample_documents_agree`.

#### The mathematical argument (replaces C1)

C1 tried to map a basic right parent to a cleared one statically; it is false.
Instead, fix a new record `x` with origin `l`, and let `d` be the first *old*
record after `l` (`nextOld`). The *far* right parent `farRP L l` is `d` if
`d.originLeft = l`, else `none`. It is computed separately in each list, so
clearing may change it (from the tombstone `d` to the next kept old record `r`,
or to `none`).

**Invariant `PairCls`.** For every new record, its basic and cleared right
parents are in the same class (`Cls`):
- both far: `farRP` of the basic list and `farRP` of the cleared list; or
- equal and *near*: a new record lying before the next old record
  (`BeforeNext`), or `none` when the origin `l` is itself new.

**Why the comparisons agree (`cls_cmp`).** The scan compares right anchors
only between records with the same origin. In both lists, for such records:
- near records are ordered among themselves the same way (`sig` is strictly
  monotone on kept records);
- near records lie strictly before far ones;
- all far values are equal.

A new origin has `farRP = none` in both lists, since old records have old
origins.

**Why a new record is classified (`newRecord_cls`).** If the first present
record after the gap is old (or there is none), both right parents are far.
Region facts give this: old records are always present, and the first kept
record after an old tombstone is old (`tombChain`, from `TombSucc`).

If the first present record `p` is new, it is the same record in both lists.
Then `p.originLeft = l` whenever `l` is old or the list start
(`first_new_ol`). This needs:
- closure of the prepare version under origins;
- "a record comes after its origin";
- **(J)**: no old record lies strictly between a new record's origin and the
  record.

(J) is a new invariant, preserved because the destination never passes a
present record (`scan_le_present`).

**Assembly.**
- `scan_rel` instantiates the generalized loop simulation `loop_rel`.
- `pair_insert` re-establishes the relation after an insertion; a fresh new
  record changes neither `farRP` nor `BeforeNext`.
- Count-only steps keep ID, origin and right parent (`ClearingKeys.lean`).
- `fstep` / `ffold` mirror `gstep` / `gfold`.

#### Testing (not proof)

`validation/optimization/FullClearingCheck.lean 300 14 7`:
- 300 random graphs;
- 1,445 critical points, 862 of them with concurrent later insertions;
- 0 document mismatches for `replayClearedAt` at every critical point, and
  0 for `replayFullClearing`.

#### Remaining obligations

* Repeated full clearing at several critical versions (an online variant of
  `replayFullClearing`) is not proved. After the first clearing the state is
  no longer basic-reachable. Reusing `ffold` needs a re-setup lemma relating
  the cleared state at a later critical version to the basic one, with the
  union of the removed sets (as `online_resetup` does for compression).
* The paper's placeholder and run-length representation and B-tree internals
  remain out of scope.

### Session of Nov 27: repeated unrestricted full clearing (machine-checked)

Branch `claude/repeated-full-clearing`, based on `full-clearing-concurrent`
(`65b7b1e`). No earlier definition or theorem statement was changed. No
`sorry`, `admit` or custom axiom. Every new theorem shows
`propext, Classical.choice, Quot.sound`; the kernel-checked examples show
`propext` only (`validation/AxiomCheck.lean`).

#### Results (`Proofs/RepeatedFullClearing.lean`)

* **Executable** `replayRepeatedClearing`: the basic step `replayOneEvent`
  over the topological schedule; after every event whose version is critical
  (`criticalAfter`, the same test `optWalk` and `replayCompressedOnline` use) the
  context is replaced by `clearCtx c` = `{ c with merge := clearTombstones c.merge }`.
  So every tombstone of the current, already cleared, state is dropped at
  every critical version. Nothing restricts concurrent insertions or deletions.
* **`repeatedClearing_document_eq`** (hypothesis: `StructurallyValid G` only):
  `(replayRepeatedClearing G).map doc = (replayEgWalkerState G).map doc`,
  i.e. same visible tagged document and same failure behaviour. It combines
  `repeatedClearing_document_eq_of_some` and `repeatedClearing_none`.
* **`egWalkerRepeatedClearing_satisfies_strong_list_spec`**:
  `StrongListSpec egWalkerReplayRepeatedClearing`, via `strongListSpec_of_agree`.
* Kernel-checked `multiClearExample_*`: critical versions after events 1, 2, 3
  and 6 (four clearings, `repeatedClearCount = 4`); concurrent insertions after
  the clearings at 3 and 6 (`insertOrderedFrom` false at both); the final right
  parents differ from the basic replay *and* from the one-time
  `replayFullClearing`; the documents agree. At both tombstone-removing
  clearings a far right parent changes (`b` → `none`, `x` → `y`).

#### Proof

* **Invariant `RInv G sch i b c`**: there is a latest clearing point `k ≤ i`
  with tombstone set `T` (of the *basic* state at `k`) such that
  - `PreFacts`, `PostInv`, `TombSucc` hold for the basic context `b` after the
    critical prefix `sch.take k` (basic-only facts);
  - `FRel T O b c` with `O` the IDs of `sch.take k` (the one-time relation:
    `GRel`, `PairCls`, `ShapeFacts`);
  - every event from position `k` on has all of `sch.take k` in its past.
  `rinv_zero`: it holds initially (`k = 0`, via `clear_setup`).
* **Between critical versions** the existing `fstep`, `postInv_step`,
  `tombSucc_step` preserve `RInv` unchanged; `fstep_rev` gives the failure
  direction. No new insertion/scan reasoning was needed: `scan_rel`, the
  near/far classes and (J) are reused through `fstep`.
* **Re-setup `rclear_resetup`** at a new critical version `k' ≥ k`:
  - `PreFacts`/`PostInv`/`TombSucc`/`ShapeFacts` for `T' = oldTombs b` come
    from `clear_setup` applied to the basic state at `k'`;
  - `PairCls` is vacuous: at a critical version every record is old;
  - items: `eraseRPs (filter vis c) = filter vis (eraseRPs (dropIds T b))
    = eraseRPs (filter vis (dropIds T b)) = eraseRPs (filter vis b)
    = eraseRPs (dropIds T' b)`. The third step uses `tomb_invisible`: every
    record of `T` is still invisible in the basic state;
  - deletion logs: for an unapplied id neither log has an entry (the basic
    log only names applied deletions; the cleared log is a filter of a log
    that agrees with it outside `O ⊆ O'`).
* **Main insight.** `FRel` refers only to the *basic* state's tombstones, not
  to the cleared state's history. Earlier clearings are absorbed into
  "basic state minus its current tombstones, up to `rightParent`", so after
  each re-setup the relation is exactly the one the one-time proof starts
  from. No union of removal sets has to be tracked (unlike `online_resetup`,
  where `R ++ R₂` was needed because compression removes only some
  tombstones).
* `rclear_sim` is the combined forward/failure simulation (structured like
  `online_sim`); the document equality at the end uses `tomb_invisible` and
  `effect_dropIds`, as in `cleared_document_eq`.

#### Testing (not proof)

`validation/optimization/RepeatedClearingCheck.lean`:
* `300 14 7`: 1,445 clearings; 261 graphs with ≥ 2 clearings, 190 of them with
  concurrent insertions after at least two clearings, 216 with at least two
  tombstone-removing clearings; 0 document mismatches.
* `300 16 11`: 1,518 clearings, 268 graphs with ≥ 2 clearings (213 with
  concurrent insertions after ≥ 2 clearings), 0 mismatches.
* `300 16 23`: 1,597 clearings, 280 graphs with ≥ 2 clearings (221 with
  concurrent insertions after ≥ 2 clearings), 0 mismatches.
* The random generator only produces valid edits (0 basic failures), so the
  failure direction is covered by the proof (`repeatedClearing_none`), not by
  this test.

`lake exe egwalker` now also checks one-time and repeated full clearing on
`fullExample` and `multiClearExample` (21 checks, all pass).

#### Remaining limitations

* Proved for the list-based record model with `clearTombstones`. The paper's
  placeholder / run-length state and B-tree internals are not modeled.
* Results are document equalities (and specification transfer); the
  repeatedly cleared *state* is provably different from the basic state.
