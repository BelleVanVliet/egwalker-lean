# Eg-walker modeling and implementation decisions

This document distinguishes user-approved decisions from provisional implementation choices. It is a chronological explanatory log, not evidence of compiler verification.

> **Current status.** Every decision below is implemented in the final development, except the `TaggedChar` → `InsertedChar` rename (deferred). Statuses such as "pending compiler verification", "pending validation", "not implemented" or "unverified" describe the state when the row was written. Later rows and the annotations *(resolved: …)* record how each was settled. The current proof status is in `PROOF_AUDIT.md` (Part I). In summary: the whole project compiles with Lean 4.35.0 and has no `sorry`. The basic executable is proved to satisfy `StrongListSpec`. Every listed optimization, including one-time and repeated full tombstone clearing, is proved, and the executable is validated against the authors' reference on trace prefixes.

## Core modeling decisions

| Decision | Alternatives / tradeoff | Status | Rationale / provenance |
| --- | --- | --- | --- |
| Use `Char` for insertion payloads | Generic element type would be more reusable but add proof complexity. | User-approved | Focus the formalization on collaborative text editing. |
| Event IDs use `(replica, sequence number)` | Globally unique numeric IDs are simpler but less representative of distributed creation. | User-approved | Reflect per-replica event identity. |
| Store explicit causal parents in events | An abstract `HappensBefore` relation alone would be simpler to specify but harder to compute. | User-approved | Support executable graph traversal and causal proofs. |
| Represent documents with lists | Balanced trees/index structures are more efficient but harder to verify. | User-approved in principle | Abstract data-structure optimization while retaining editing semantics. |
| Separate basic correctness from optimized equivalence proofs | Prove optimized implementation directly, or prove against a simpler baseline first. | User-approved plan | Make correctness and performance optimizations independently reviewable. |
| Use list-based shared `MergeItem` records with prepare/effect fields | Two separate synchronized structures are another option. | Provisional implementation choice | Closely models simultaneous causal and merged views; revisit if correctness requires changes. |
| Resolve deletions to insertion-event identities in prepare state | Reuse numeric deletion index in effect state (incorrect under concurrency). | Routine implementation detail | Author's numeric index refers to author's causal context. |
| Track deletion event ID and target insertion ID separately | Recompute the target each time, or store target mapping. | Provisional implementation detail | Makes retreat/advance robust when indices move. |
| Retain `FrontierExists` separate from `ValidFrontier` | Inline existence condition. | User-approved | Reusable predicate for proofs. |
| Rename `TaggedChar` to `InsertedChar` | `TaggedChar`, `IdentifiedChar`. | User-approved, pending refactor *(not done: the name is still `TaggedChar`; the abbreviation is used only in `StrongListSpec.lean`, but renaming it changes the specification file, so it is deferred to after submission, see `REFACTOR_OPPORTUNITIES.md`)* | Communicates that character identity comes from insertion. |
| Prefer computable implementation, permit classical specification proofs | Entirely constructive specifications; unrestricted classical decision procedures. | User preference | Keep replay executable while allowing simple mathematical reasoning. |

## Pending major decisions

No major decision is awaiting approval at this step. Future deviations from the paper's merge semantics, ordering rules, or proof scope must be discussed with the user first.

## Executable replay decisions (Checkpoint 2)

| Decision | Alternatives / tradeoff | Status | Rationale / provenance |
| --- | --- | --- | --- |
| Keep deletion target IDs in `MergeState` and apply effect deletion only once | Recompute numeric deletion positions after retreat/advance (incorrect under concurrency); mutate effect state during retreat (would undo already-merged history). | Routine implementation choice; subject to reference validation *(resolved: validated against the reference, and deletion correctness proved via `WalkInvariant`)* | Supports causal context navigation while keeping already-merged effects separate. This does **not** settle concurrent insertion tie-breaking. |
| Deterministically select a ready event using lexicographic `(replica, seq)` order | Input-order selection would make traversal unstable across permutations. | Routine implementation detail; not character order | Selects among topologically ready events only; CRDT insertion ordering must independently ensure convergent text. |
| Move prepare state using reverse-topological retreat followed by topological advance | Rebuild prepare state from scratch each event. | Routine implementation choice *(resolved: compiled, validated, proved: `walkInvariant_of_replay`, `prepare_reconstruction`)* | Directly follows the paper's retreat/advance scheduling principle, using simple list scans. |

## Executable replay additions (Nov 12)

| Decision | Alternatives / tradeoff | Status | Rationale |
| --- | --- | --- | --- |
| Add `originLeft` and `rightParent` to each temporary merge record | Numeric index-only placement cannot resolve concurrency | Reference-derived implementation detail *(resolved: validated byte for byte against the reference)* | The author's TypeScript replay records origin metadata and scans concurrent insertions. |
| Recompute the causal prepare version before applying each event | Replay an entire previous document from scratch | Routine implementation choice | Reuses our existing retreat/advance helpers and follows the paper's basic walker. |
| Maintain a separate `replayEgWalker : EventGraph → Option Document` entry point | Immediately replace the opaque proof placeholder | Temporary architecture choice *(resolved: `egWalkerReplay := egWalkerReplayTotal`)* | Do not modify any correctness proofs until the user reviews them together with us. |

**Major question pending reference conformance** *(resolved: the active branch is used, and C2/A2 trace prefixes match the reference byte for byte; no FugueMax equivalence is claimed)*: The TypeScript reference currently uses a conditional right parent (its uncommented "Fugue version") while its comment also shows an alternative FugueMax right parent. These can yield different concurrent insertion orders. The initial port follows its **uncommented executable branch**, not an invented rule. Before finalizing the chosen variant for the proof and C2 validation, confirm the intended paper/reference semantics with the user. Do not silently change the ordering algorithm.

| Follow the authors' active TypeScript reference ordering rule for basic replay | Implement FugueMax separately and prove an isomorphism first. | User-approved reference-compatibility choice *(resolved: tested against the reference)* | Limits Checkpoint 2 to conformance with the reference implementation, without claiming a Fugue/FugueMax equivalence theorem. |

## Implementation choices recorded (Nov 12)
- **Basic checkout by causal-history filtering (assistant routine choice; provisional):** Reconstruct a requested frontier by following parents and replaying the selected causal subgraph. This avoids introducing the planned critical-version optimization before validating basic replay. Alternative: incremental cached checkout; deferred until optimization stage.
- **Inspectable trace (assistant routine choice):** A pure trace function records prepare/effect snapshots at each step to help diagnose reference mismatches; it does not alter replay or the specification.
- **User-approved constraint:** No correctness-proof edits while building the executable; compile/test only after completing source implementation.

## Source organization decisions (November 25, 2026)

| Decision | Alternatives / tradeoff | Status | Rationale |
| --- | --- | --- | --- |
| Consolidate 104 proof files to 28 by mathematical purpose and split the original 4,334-line `Correctness.lean` | Retain one-theorem files; deeply reconstruct minimal import DAG at once | Assistant organizational choice *(resolved: compiles; `verify_refactor.sh` passes)* | Makes the project navigable without modifying theorem statements and proof bodies; original ZIP remains rollback reference. |
| Keep conservative topological module imports for this first refactor | Prune every redundant edge immediately | Provisional; revisit after a successful build | Original proof dependencies are an almost linear chain. Preserving that order minimizes typechecking risk in a Lean-less environment; not all retained dependencies are mathematically necessary. |
| Move original `opaque egWalkerReplay` and its single `sorry` into final `Proofs/Correctness.lean` | Change the theorem interface before a reviewed modeling decision | User's unchanged statement; structurally relocated by assistant | No proved module needs to import the unproved theorem. The executable/opaque gap was documented as open (resolved Nov 28: `egWalkerReplay := egWalkerReplayTotal`). |
| Create `EgWalker.Proofs` as a central proof entrypoint | Ask callers to import many internal modules | Assistant organizational choice | One stable import for main results and regression checks; original theorem names remain under namespace `EgWalker`. |
| Connect the executable to a total or partial-aware strong-list specification | Continue with unconstrained opaque function | **Modeling decision required; not implemented** *(resolved: see the Nov 28 row below)* | `replayEgWalkerTagged` returns `Option TaggedDocument`, while the specification accepts a total `EventGraph → TaggedDocument`. A proof about the opaque constant would not verify the executable. |

**No change** was made to the user's approved representations: `Char`, per-replica event IDs, explicit parents, list-based internal state, prepare/effect semantics, or two-stage baseline-versus-optimization verification.


## Auxiliary proof invariants (November 26, 2026)

| Choice | Alternatives | Status | Rationale |
| --- | --- | --- | --- |
| Introduce `OnlyEventMembershipChanges` to describe a one-event prepare-version transition | Assume global old/new membership equivalence for every record | Assistant proof-organization choice (not a change to event/replay semantics); scheduler link still open *(resolved: `walkInvariant_of_replay`)* | Explicitly captures the local causal fact required by the deletion-count induction. |
| Introduce `UniqueRecordedDeletionIds` and prove preservation under successful new deletions and prepare-only changes | Assume a selected ID's deletion target is automatically unique without a replay invariant | Assistant auxiliary invariant *(resolved: compiled and used)* | Proves that the executable lookup's first match identifies all occurrences because only one can exist. |

No user-approved modeling representation or proof target was changed.


## Deletion version-step proof boundary

A retreat uses `List.erase`, which removes only one occurrence
of an event ID. The new retreat theorem therefore treats the
unambiguous inverse-of-prepend case. General scheduler retreat
correctness must justify version membership and duplicate-freedom
*(resolved: `WalkInvariant`, `Proofs/WalkInvariant/ReplayWalkInvariant.lean`)*.

No executable modeling decision has changed.

## Scope and interface decisions (November 25–26, 2026)

| Decision | Status | Rationale |
| --- | --- | --- |
| Non-interleaving is **excluded** from the required (Sunday) scope | Student decision (superseded Nov 29: included as an extension, see below) | Strong list specification is the primary target; non-interleaving is a separate property. |
| Main theorem will use the totalized executable `fun g => (replayEgWalkerTagged g).getD []`, **together with** a separate proof that replay succeeds on the relevant valid graphs | Student-approved, provisional | Keeps `StrongListSpec` unchanged; the success theorem prevents the default from hiding failures. |
| A conditional `StrongListSpec` theorem assuming `RestrictionLaw` (B2) is an intermediate milestone; the unconditional theorem remains the final objective | Student decision | `RestrictionLaw` is an explicit hypothesis, never an axiom. |
| Strengthened reachable invariant `WalkInvariant` (closed prepare version, causal deletion targets) replaces the false unrestricted `ReachableScheduledPrepareCountLaw` | Assistant proof-organization choice, no semantic change | The original law was refuted by a machine-checked counterexample. |
| `opaque egWalkerReplay` replaced by `def egWalkerReplay := egWalkerReplayTotal`; `egWalker_satisfies_strong_list_spec` proved from `egWalker_strong_list_spec` (Nov 28, 2026) | Student-approved | Before the change, no theorem used the placeholder; only `Correctness.lean` referred to it. `StrongListSpec` and the executable are unchanged. `egWalkerReplay_valid_iff_succeeds` shows that the `[]` default never applies on valid graphs. This resolves the "connect the executable" row above. |
| The optimized executable (`EgWalker/Optimized.lean`) is a **separate** implementation; the verified basic engine is unchanged | Student instruction | `optimized_replay_eq` proves state equality, so the strong list specification transfers by rewriting. |
| Critical version = every replayed event lies in the last event's version, and every later event has all of them in its causal past | Assistant definition, documented | The second condition is the paper's notion of a critical version. The first ensures that the current prepare version already covers the forgotten history, so no "move to the critical version" step is needed. |
| History clearing proved first; tombstone clearing left **unverified** | Assistant scoping under the deadline *(resolved: run compression proved, then full clearing once (`cleared_document_eq'`) and repeatedly (`repeatedClearing_document_eq`))* | Removing tombstones changes the `rightParent` metadata of later records. A proof needs a simulation up to metadata, not state equality. The randomized check finds no counterexample. |
| Non-interleaving stated as a separate predicate `NonInterleaved` over the record order and the visible document; `StrongListSpec` unchanged | Student instruction | It is proved for tree-chain passages. Contiguity is documented as false. |
| No major file reorganization (DAG restructuring of the linear proof chain) | Requires student approval | Proposed in `REFACTOR_OPPORTUNITIES.md`; not done before submission. *(Later approved and done on `claude/proof-architecture-refactor`; see below.)* |
| Prove **tombstone-run compression** (keep the first tombstone of each run) instead of full tombstone clearing | Assistant scoping, Nov 26 evening | Full clearing changes `rightParent` metadata (machine-checked counterexample `tomb_states_differ`). Run compression admits an exact simulation: the removed records are never scanned, never an anchor, never the first present record, and never directly preceded by a new record. |
| Non-interleaving for *typed passages*: each step's only parent is the previous character, inserted directly after it (forward) or directly before it (backward); only the first characters need to be concurrent | Assistant definition, documented | This matches the Fugue notion of forward/backward non-interleaving. Contiguity is excluded because it is false. |
| Full tombstone clearing proved via a simulation **up to `rightParent`** (`eraseRPs`), under the hypothesis that post-critical insertions are causally ordered (Nov 26, late) | Assistant scoping, documented | The exact state differs (`tomb_states_differ`), and static right-parent maps are refuted (C1). The scan never reads `rightParent` when every record is present. This covers sequential continuations and concurrent deletions. Concurrent insertions remain open: one scan lemma, stated in `PROOF_AUDIT.md` *(resolved: `scan_rel` via near/far classes; see the rows below)*. |
| `validation/check_refactor.py` now requires **no** `sorry`/`admit`/`axiom` declarations and `egWalkerReplay := egWalkerReplayTotal` | Assistant maintenance | The old check expected the inherited main-theorem `sorry` and the `opaque` placeholder, which no longer exist, so `verify_refactor.sh` failed. `#print axioms` (`validation/AxiomCheck.lean`) remains the authoritative check. |

## Full tombstone clearing (November 26–27, 2026)

| Decision | Alternatives | Status | Rationale |
| --- | --- | --- | --- |
| Prove unrestricted full clearing through right-parent **classes** (near/far, `Cls`, `PairCls`) and invariant (J), not a static right-parent map | Static map C1 (false); restricting concurrent insertions | Assistant proof design; machine-checked (`scan_rel`, `cleared_document_eq'`) | The right parents really differ after clearing (`fullExample_states_differ`), but within a class the scan's comparisons agree. |
| State the full-clearing results as **document** equality, including failure (`Option` equality) | State equality (false) | Assistant; machine-checked | State equality is refuted by kernel-checked counterexamples. Equality of `Option` documents also transfers failure, which gives `StrongListSpec` by `strongListSpec_of_agree`. |
| Repeated clearing: re-establish the one-time relation at each critical version (`rclear_resetup`) instead of tracking the union of removed sets | Union of removal sets, as for online compression | Assistant proof design; machine-checked (`repeatedClearing_document_eq`) | `FRel` refers only to the basic state's tombstones, so earlier clearings are absorbed. |
| Clearing points are chosen by the executable's own `criticalAfter` test | Take clearing points as hypotheses | Assistant; machine-checked | So `repeatedClearing_document_eq` needs only structural validity. |

## Submission cleanup (November 27, 2026)

| Decision | Status | Rationale |
| --- | --- | --- |
| Documentation and comment-only cleanup; no theorem, definition or proof changed | Assistant; verified by comparing comment-stripped sources against `db361a0` | Submission readiness without risk to the verified build. |
| Larger refactors (DAG imports, deprecation fixes, module renames) deferred | Recorded in `REFACTOR_OPPORTUNITIES.md` | They touch proof bodies or module structure, which needs student approval. |

## Proof-architecture refactor (November 27, 2026)

Student-authorized; developed on branch `claude/proof-architecture-refactor` and merged into `main` by fast-forward (pre-refactor `main` = tag `main-before-refactor`, `9dc1073`).

| Decision | Status | Rationale |
| --- | --- | --- |
| Imports = exactly the modules whose declarations are used, transitively reduced | Assistant; computed by `tools/refactor/DepAnalysis.lean` and `mindag.py` | The import graph then shows the real logical dependencies (longest chain 88 → 51). |
| Move lemmas that sat in a later module for historical reasons to their conceptual home, unchanged; generic `List`/`EventId`/event-graph facts into `Proofs/Basic/` | Assistant; checked by declaration fingerprints | Domain proofs no longer interleave generic facts; independent branches no longer import each other. |
| Every optimization module ends with its own `…_satisfies_strong_list_spec` corollary; `SpecTransfer` keeps only the transfer principle | Assistant | One uniform pattern; the principle depends only on the specification. |
| Directories by proof step (`Causal`, `Replay`, `WalkInvariant`, `Spec`, `Reorder`, `Fugue`, `Optimization`, `Tombstone`, `Clearing`, `Interleaving`); `Correctness.lean` stays at the top | Assistant; `git mv` | Mirrors the narrative of `PROOF_ARCHITECTURE.md`. Module paths changed, declaration names did not. |
| Keep duplicate lemmas with different names, and unused hypotheses in theorem statements | Assistant | Removing public names or hypotheses would change the interface or statements. |
| Acceptance criterion for each batch: identical fingerprints of all user declarations (name, kind, type, definition body) against `9dc1073`, plus the full verification suite | Assistant | Statement preservation is checked mechanically, not by inspection. |

## Proof redesign (December 2026)

Student-authorized; branch `claude/proof-redesign`, not merged.

| Decision | Status | Rationale |
| --- | --- | --- |
| One generic simulation theorem (`lockstep` over position-indexed folds `ifold`, results related by `Option.Rel`) for every optimization | Assistant; checked by fingerprints | The optimizations are all "the same fold, a related step"; the induction is proved once and each proof states only its relation and one step. Failure transfer is part of `Option.Rel`, so document equality as `Option` follows directly. |
| Eg-walker invariants stay separate from the framework (`Simulation/Lockstep` has no Eg-walker content; `PostCritical`, `FRel`, `OptRel` stay in their modules) | Assistant | The generic part is reusable; the mathematical content of each optimization remains visible. |
| Do not unify `GRel`, `SeqRel`, `FRel` | Assistant | They differ in substance (exact, up to `rightParent`, near/far classes). |
| Executables keep their definitions; their fold form is proved (`onlineFold_eq`, `repeatedClearFold_eq`, `optWalk_eq_ifold`, `fastFold_eq_ifold`) | Assistant | Executable definitions must not change. |
| Superseded induction drivers removed, listed with replacements; every other name kept, duplicates as one-line applications | Assistant | Public names stay; duplicated arguments disappear. |
| Fingerprints hash `match` auxiliaries by content | Assistant | Lean shares a matcher between equal definitions of one module; moving one of them changes the matcher's name, not the definition. |

