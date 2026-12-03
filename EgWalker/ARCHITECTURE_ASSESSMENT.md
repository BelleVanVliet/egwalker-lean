# Architecture assessment (proof redesign, December 2026)

This assessment was written **before** any code was changed on branch
`claude/proof-redesign` (based on `2be069d`, the licensing audit, whose Lean
sources are identical to `main` = `8e1f18a`). It records what makes the
development harder to read than it needs to be, which unifications are
realistic, and which were judged too risky or not worth it. The outcome of
each item is recorded at the end (section 6) after the work was done.

Baseline (clean build, Lean 4.35.0): 107 Lean modules (89 proof modules),
39,959 lines; `lake build` 216 jobs, 11 warnings; 21/21 regression checks;
70 theorems in `validation/AxiomCheck.lean`, only `propext`,
`Classical.choice`, `Quot.sound`; longest import chain 51 modules.

## 1. The largest sources of unnecessary complexity

### 1.1 Five hand-written simulations of one pattern

Every tombstone optimization is proved by a *simulation after a critical
version*: replay the basic engine and the optimized engine side by side from
schedule position `k` and keep a relation between the two contexts. The
development contains eight hand-written induction drivers for this one
pattern:

| Driver | Module | Relation | Direction |
| --- | --- | --- | --- |
| `sim_fold` | `Tombstone/TombstoneCompressionReplay` | `c = dropCtx R b` | both (exact) |
| `tombSucc_fold` | same | — (basic-only invariant) | — |
| `seq_fold` | `Clearing/SequentialClearing` | `SeqRel` | forward |
| `gfold` | `Clearing/InsertSequentialClearing` | `GRel` | forward |
| `ffold`, `ffold_rev` | `Clearing/FullClearing` | `FRel` | forward, backward |
| `online_sim` | `Tombstone/TombstoneOnline` | `OnlineInv` (with re-setup) | both |
| `rclear_sim` | `Clearing/RepeatedFullClearing` | `RInv` (with re-setup) | both |

Each driver repeats the same 20–30 lines of schedule bookkeeping before it
can call its one-step lemma: `sch[i]? = some e`, `sch.drop (i+1) = rest`,
`sch.take (i+1) = sch.take i ++ [e]`, the decomposition
`sch = sch.take k ++ (sch.take i).drop k ++ e :: rest`, freshness of `e`
with respect to the critical prefix, and the extended replay prefix. The
mathematical content of each driver is one sentence ("the step lemma
preserves the relation") but it is buried under this bookkeeping.

The final theorems repeat a second pattern: split the basic replay at `k`,
obtain the context at the clearing point, run the driver, and conclude
document equality from "the cleared records are the basic records minus
tombstones, up to `rightParent`". `compressed_replay_eq`,
`cleared_document_eq`, `cleared_none`, `cleared_document_eq_insertOrdered`,
`cleared_document_eq_sequential`, `repeatedClearing_document_eq_of_some` and
`repeatedClearing_none` each spell this out (20–60 lines each).

### 1.2 Duplicated setup at a critical version

* `critical_setup` (compression) is literally `critical_setup_gen` (online
  compression) for one particular removal set: the 75-line proof body appears
  twice.
* The facts "the executable test `criticalAfter` holds ⟹ the prepare version
  contains the prefix (`hbase`) and every later event has the prefix in its
  past (`hfut`)" are derived four times: `critical_hyps`, inside
  `compressed_document_eq_of_critical`, inside
  `cleared_document_eq_of_insertOrderedFrom`, and inside
  `cleared_document_eq_of_sequentialFrom` (about 30 lines each).
* The initial relation `GRel T O c0 (clearCtx c0)` is proved twice, verbatim
  (`clear_setup` and `cleared_document_eq_insertOrdered`, 40 lines each), and
  its `SeqRel` analogue a third time.

### 1.3 The "prepare both sides" prelude

`gstep`, `fstep` and `fstep_rev` begin with the same 25-line argument: the
basic context prepares; the basic context minus `T` prepares to the basic
prepared state minus `T`; the retreat/advance plans avoid old events;
therefore the cleared context prepares to a related state `Pc`, and old
tombstones are prepare-invisible. This is one lemma, stated three times
inline.

### 1.4 Duplicate lemmas under different names

The declaration fingerprints show **29 groups of theorems whose statements
are identical** (same type, different name), almost all in `Replay/`, where
several historical files proved the same count-transition and record facts
(`retreatInsertion_exact_update` = `retreatInsertion_sets_count_zero`,
`count_invariant_present_item_positive` =
`matched_insertion_present_has_positive_count` =
`matched_present_insertion_positive`, `TopoOrder.nodup` =
`topo_unique_ids`, …). Each copy has its own proof body.

### 1.5 Three very large, concatenated modules

`Causal/Scheduling.lean` (2,190 lines), `Replay/InsertionInvariants.lean`
(1,251) and `Causal/ReplayPrefix.lean` (823) are concatenations of earlier
files: each still carries several `# Title` headers, one per original file.
`Scheduling.lean`, for example, contains replay-step witnesses (not about
scheduling at all), scheduler soundness, scheduler progress, the proof that
structural validity implies progress, and schedule coverage.

### 1.6 Executables defined in proof modules

`tailTombIds`, `compressTombstones`, `dropCtx`, `replayCompressedAt`,
`onlineFold`, `replayCompressedOnline`, `criticalAt`, `lastCriticalPoint`,
`replayFullClearing`, `clearCtx`, `repeatedClearFold`,
`replayRepeatedClearing` and `repeatedClearCount` are defined in the middle
of proof modules, while the other optimizations live in
`EgWalker/Optimized.lean`. A reader looking for "the algorithm" cannot find
it in one place, and a validation program that only needs the executable has
to import proofs.

### 1.7 An artificial edge in the dependency graph

The longest import chain (51 modules) ends
`… Correctness → TombstoneOnline → SequentialClearing → … → RepeatedFullClearing`.
The clearing proofs do not use the main theorem; they reach `Correctness`
only because `TombstoneOnline` mixes the post-critical invariants they need
(`critical_setup_gen`, `tomb_invisible`, `critical_facts`) with the online
compression's specification corollary.

## 2. Which proofs can realistically be unified

1. **A generic lockstep-simulation theorem** (no Eg-walker content). For an
   indexed fold `ifold step i xs s` (fold `step i` over `xs`, incrementing the
   position) and an invariant `Inv : Nat → β → γ → Prop`: if one step of the
   two systems is related by `Option.Rel (Inv (i+1))` whenever `Inv i` holds,
   then the two whole folds are related by `Option.Rel (Inv (i + n))`. A
   forward-only variant covers the simulations without a backward step.
   `Option.Rel` (Lean core) says "both fail, or both succeed with related
   results", which is exactly the shape of `cleared_document_eq'`,
   `online_replay_eq` and `repeatedClearing_document_eq`. Plain
   `List.foldlM` is the constant-step special case, and `onlineFold` /
   `repeatedClearFold` are extensionally `ifold` with a "reset at critical
   versions" step; both bridges are proved, so **no definition changes**.

2. **A `PostCritical` structure** bundling the basic-only facts that every
   tombstone simulation threads: the basic context is the replay of
   `sch.take i`; `k ≤ i`; `PreFacts`, `PostInv`, `TombSucc` relative to the
   critical prefix `sch.take k`; every event from position `k` on has the
   prefix in its causal past. With one step lemma (`PostCritical.step`) and
   one accessor that produces the decomposition and freshness facts the
   existing step lemmas expect (`PostCritical.split`), the bookkeeping is
   written once.

3. **Shared critical-version lemmas**: one setup lemma
   (`critical_setup_gen`, with `critical_setup` derived from it), one
   "executable test gives the hypotheses" lemma (`critical_hyps`), one
   "initial relation" lemma for `GRel`, one "documents agree" lemma for a
   relation up to `rightParent` and old tombstones, and one "split the basic
   replay at `k`" lemma.

4. **One "prepare both sides" lemma** (`cleared_prepare`) for `gstep`,
   `fstep`, `fstep_rev`.

5. **The 29 duplicate groups**: each later copy becomes a one-line application
   of a canonical lemma. Statements and names are unchanged.

## 3. Where abstraction improves readability (and where it does not)

* **Yes: simulation.** The concept "simulation up to a relation, with
  failure transfer" is the actual mathematical content of sections 6, 8 and 9
  of `PROOF_ARCHITECTURE.md`. Making it a theorem lets each optimization be
  read as: *relation* + *setup* + *one step* + *re-setup* (if repeated) ⟹
  *equivalence*. The Eg-walker-specific invariants (`PostInv`, `FRel`,
  `PairCls`, (J)) stay where they are; only the generic driver is shared.
* **Yes: `PostCritical`.** It names the hypothesis that all tombstone proofs
  share and documents it in one place.
* **No: a common relation type for `GRel`, `SeqRel`, `FRel`.** They differ in
  substance (exact equality vs. equality up to `rightParent` vs. near/far
  classes); unifying them would hide the reason each one is needed.
* **No: a type class for "optimizations"**. The six spec corollaries already
  share `strongListSpec_of_agree`; a class would add vocabulary without
  removing an argument.

## 4. Changes judged too risky or of too little benefit

| Idea | Decision | Reason |
| --- | --- | --- |
| Re-prove the `Replay/` count chain from fewer, stronger invariants (`REFACTOR_OPPORTUNITIES.md` item 10) | not attempted | needs new proofs about the walk invariant across ~10 modules; the chain is real (each module uses its predecessor); the benefit is a shorter import chain, not clearer mathematics |
| Change `onlineFold` / `repeatedClearFold` to be literally `ifold` | rejected | changes executable definitions; proved extensional equality instead |
| Remove duplicate lemma *names* | rejected | names are part of the public interface; bodies are deduplicated instead |
| Derive `BEq EventId` from `DecidableEq` (item 8) | rejected | changes an executable instance |
| Rename `TaggedChar` (item 7) | rejected | edits the specification file |
| Retire `ConditionalSpec`, `RestrictedSpec`, `ReachablePrepareLaw` (item 9) | rejected | the final theorem is assembled from `RestrictedSpec`; `ReachablePrepareLaw` holds the counterexample that motivated `WalkInvariant` |
| Merge `SequentialClearing` / `InsertSequentialClearing` into `FullClearing` | rejected | they are historical special cases with their own theorems and examples (kept as documented proof history) |

## 5. Verification plan

* After each batch: build the affected modules; then `lake build`.
* **Statement preservation.** Declaration fingerprints
  (`tools/refactor/DepAnalysis.lean fingerprint`) are compared against the
  baseline by a stricter checker (`tools/refactor/fpdiff.py`, new):
  every baseline declaration must still exist with the **same type**, every
  definition, structure and inductive with the **same body**; the only
  permitted differences are new declarations and changed *proofs* (theorem
  values are not compared). The 70 theorems of `AxiomCheck.lean` must have
  identical types and identical axiom sets.
* **Executable behaviour.** Definition bodies are fingerprinted (moving a
  definition keeps its hash), and the outputs of `lake exe egwalker` and of
  the randomized differential tests with fixed seeds are compared byte for
  byte before and after.
* Full suite periodically: `tools/refactor/fullverify.sh`,
  `check_project.py`, `check_refactor.py`, Python unit tests,
  `forbidden.py`, `checklinks.py`.

## 6. Outcome

Branch `claude/proof-redesign` (not merged, not pushed). Every batch was
checked by `fpdiff.py` (statements and definitions), a full build and the
behavioural snapshot.

| Item (section 2) | Result |
| --- | --- |
| 1. Generic lockstep simulation | **Done.** `Proofs/Simulation/Lockstep.lean` (`ifold`, `lockstep`, `forward`, `ifold_invariant`, `Option.Rel` lemmas) and `Proofs/Simulation/ReplayFolds.lean` (every executable as a fold). Applied to *all* optimizations, not only the tombstone ones: history clearing (`opt_step`), memoized closure (`fast_step`), run compression (`compressed_continuation`), online compression (`online_step`), special-case clearing (`seq_sim_step`, `PostCritical.gstep`), full clearing (`frel_step`), repeated clearing (`rclear_step`). `onlineFold` and `repeatedClearFold` are proved to be the same fold with different edits; definitions unchanged. |
| 2. `PostCritical` | **Done.** `Proofs/Tombstone/PostCritical.lean` with `step`, `view`, `fold`, `invisible`, `postCritical_setup`. |
| 3. Shared critical-version lemmas | **Done.** `critical_setup` derived from `critical_setup_gen`; `critical_hyps` used instead of three inline copies; `grel_setup` (was proved twice); `filter_visible_eq_dropIds`, `effect_of_cleared`, `frel_document`; `two_phase_map_eq`, `two_phase_forward`, `replayEgWalkerState_split`. |
| 4. "Prepare both sides" | **Done.** `cleared_prepare`, used by `gstep`, `fstep`, `fstep_rev`. |
| 5. Duplicate lemmas | **Done.** All 29 groups: each duplicate keeps its name and statement and applies the canonical lemma (two needed an extra import edge that does not lengthen the longest chain). |
| Large modules (1.5) | **Done.** `Scheduling` → 5 modules, `ReplayPrefix` → 3, `InsertionInvariants` → 4, cut at the original section boundaries with all comments kept. Largest module 2,190 → 861 lines. |
| Executables (1.6) | **Done.** `EgWalker/Tombstones.lean`. |
| Artificial dependency (1.7) | **Done.** Clearing imports `Tombstone/PostCritical`, not online compression or the main theorem. |
| Specification corollaries | **Done (not foreseen).** `strongListSpec_of_tagged_eq`: each corollary is a one-line instance. |

**Removed internal declarations** (12): the induction drivers `sim_fold`,
`tombSucc_fold`, `online_sim`, `seq_fold`, `gfold`, `ffold`, `ffold_rev`,
`fastFold_congr`, `fastFold_congr_back`, `optWalk_sim`, and the helpers
`fstep_det`, `compressed_replay_eq.dels_persist`. Each is listed in
`tools/refactor/removed_internal.tsv` with its replacement. No statement of `AxiomCheck.lean` and no
definition changed.

**Metrics** (baseline `2be069d` → final):

| | baseline | final |
| --- | --- | --- |
| Lean modules (proof modules) | 107 (89) | 120 (101) |
| Lean lines (proofs) | 40,050 (38,290) | 39,820 (37,919) |
| largest module | 2,190 | 861 |
| modules over 800 lines | 9 | 4 |
| longest import chain | 51 | 49 |
| `Tombstone/` + `Clearing/` + `Optimization/` lines | 7,342 | 6,632 (+ 406 in `Simulation/`) |
| hand-written simulation induction drivers | 11 | 0 (one generic `lockstep`) |
| theorems in `AxiomCheck.lean` | 70 | 84 (the 70 unchanged + 14 framework lemmas) |
| build warnings | 11 | 11 (the same unused hypotheses in statements) |

**Considered and rejected** (in addition to section 4): restating the
basic-replay single-fold invariants (`walk_prefix_invariants`,
`prefix_induction`, …) through `ifold_invariant` — they are already short and
the rewrite would only rename the induction; the cross-graph fold congruence
in `Causal/SchedulePrefix` (one use, not a simulation of an optimization).
