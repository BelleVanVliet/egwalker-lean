# Refactor opportunities

*Update (December 2026):* the proof redesign on branch `claude/proof-redesign`
carried out items 5, 6 and 11 and deduplicated the duplicate lemmas of item 2;
see `ARCHITECTURE_ASSESSMENT.md`. Items 4, 7, 8, 9 and 10 remain open for the
reasons given below.

This file lists structural improvements to the proof development. None of
them is needed for correctness. The proof-architecture refactor (developed on
branch `claude/proof-architecture-refactor`, merged into `main`; the
pre-refactor `main` is tag `main-before-refactor`, `9dc1073`) carried out items 1–3 without changing any theorem statement or definition
(checked by declaration fingerprints, see `PROOF_AUDIT.md`). Every further
change needs the same check (`lake build`, `lake exe egwalker`,
`validation/AxiomCheck.lean`, `sh verify_refactor.sh`, `tools/refactor/fpcheck.py`).

| Rank | Opportunity | Benefit | Risk | Status |
| --- | --- | --- | --- | --- |
| 1 | Fix deprecation and linter warnings | medium | low | **done** (278 → 11; the 11 left are unused hypotheses in theorem statements) |
| 2 | A shared `EventId` equality/`List` lemma module | medium | low–medium | **done** (`Proofs/Basic/`); duplicates now apply one canonical proof (proof redesign) |
| 3 | Restructure the linear import chain into a DAG | high | medium | **done** (longest chain 88 → 51 proof modules; directories by proof step) |
| 4 | Make `native_validation.py` merge into `native_results.json` | low | low | open |
| 5 | Split very large proof modules | medium | medium | **done** (proof redesign: `Scheduling`, `ReplayPrefix`, `InsertionInvariants` split; largest module 861 lines) |
| 6 | Package the post-critical invariants into one structure | medium | medium–high | **done** (proof redesign: `PostCritical` and the generic `lockstep` simulation, `ARCHITECTURE_ASSESSMENT.md`) |
| 7 | Rename `TaggedChar` → `InsertedChar` | low | low, but changes the specification file | open, optional |
| 8 | Derive `BEq` from `DecidableEq` for `EventId` | medium | changes an executable definition | only with explicit approval |
| 9 | Retire historical intermediate modules | low | medium | probably never |
| 10 | Shorten the `Replay/` count chain | medium | medium | open (new) |
| 11 | Move executables defined in proof modules to `EgWalker/` | low–medium | low | **done** (`EgWalker/Tombstones.lean`) |

## 1. Fix deprecation warnings (done)

* **Done:** 499a60c renamed the deprecated lemmas (278 → 47 warnings); the
  refactor branch removed 33 unused `simp` arguments and 5 unnecessary `simpa`
  (47 → 11). The 11 remaining warnings are unused hypotheses in theorem
  statements. Removing or renaming them would change the statements, so they
  are kept.

Original description:


* **Now:** `lake build` prints 278 warnings. About 224 are deprecated lemma
  names (`if_pos` 77, `if_neg` 67, `if_false` 50, `if_true` 30,
  `List.take_succ` 4). The rest are linter notes: 34 unused `simp`
  arguments, 5 "`simp` already closes the goal", and a few unused variables.
  Most are in `TreeInsert`, `TombstoneCompression`,
  `TombstoneCompressionReplay`, `ReachablePrepareLaw`, `SequentialClearing`.
* **Proposal:** replace each deprecated name by the replacement in Lean's hint
  (for example `if_false` → `ite_false`) and drop the unused `simp` arguments.
  Do it one module at a time, rebuilding after each.
* **Benefit:** a clean build log, so that new warnings stand out, and fewer
  breakages on a future toolchain upgrade (deprecated names are eventually
  removed).
* **Risk:** low. The suggested replacements are not always drop-in (argument
  order or `simp` normal forms can differ), so some proofs need small manual
  edits. Theorem statements are unaffected.

## 2. A shared lemma module for `EventId` equality and list membership (done)

* **Done:** `Proofs/Basic/ListLemmas` (41 generic `List` facts),
  `Proofs/Basic/EventIdLemmas` (`==`/`contains` bridging lemmas, `eventIdLess`,
  `VerEq`), `Proofs/Basic/EventGraphLemmas` (`graph_event_eq_of_id`,
  `HappensBefore` facts). The lemmas were moved unchanged. Duplicates with
  different names (e.g. `eid_contains_iff`, `insertion_contains_iff_mem`,
  `contains_eq_true_iff`) now sit side by side and are kept, because removing
  public names is not allowed without approval.

Original description:


* **Now:** several modules re-prove the same small facts, for example
  `eventId_beq_implies_eq` (`EffectPreservation`), `eid_beq_iff`
  (`ClosureSaturation`), `beq_eq_decide_eid` and `contains_eq_false_iff`
  (`ReachablePrepareLaw`), `opt_eid_beq_iff` (`TreeStructure`), and
  `mem_of_contains` / `contains_of_mem` (`OptimizedEquiv`). There are about
  110 generic `List`/`filter`/`find?`/`take`/`drop` lemmas spread through the
  proof files.
* **Proposal:** a module `Proofs/Basic/ListLemmas.lean` (imported early)
  holding them once, with the duplicates turned into `abbrev`s or removed.
* **Benefit:** readers no longer meet generic list facts in the middle of
  domain proofs, and it is easier to see which lemmas are about Eg-walker.
* **Risk:** low–medium. Moving lemmas changes which names are in scope at
  each point, and the linear chain makes every later module depend on the
  change.

## 3. Restructure the linear import chain into a DAG (done)

* **Done:** each module imports exactly what it uses, computed from the
  constants its declarations reference (`tools/refactor/DepAnalysis.lean`,
  `mindag.py`). Lemmas that sat in the wrong place for historical reasons were
  moved to their conceptual homes, and the modules were moved (`git mv`) into
  `Proofs/{Basic, Causal, Replay, WalkInvariant, Spec, Reorder, Fugue,
  Optimization, Tombstone, Clearing, Interleaving}`. Optimization, compression,
  clearing and non-interleaving no longer depend on each other.

Original description:


* **Now:** the 85 proof modules form one linear import chain up to
  `Correctness` (each imports its predecessor), with a few branches after it
  (see `PROOF_ARCHITECTURE.md`, appendix). Many modules use only a few
  predecessors, so any edit early in the chain rebuilds almost everything, and
  the import structure does not show the logical dependencies.
* **Proposal:** compute each module's actually used imports (for example by
  removing imports one at a time and rebuilding, or with a "shake"-style tool)
  and replace the chain by the minimal DAG. Group the modules into
  subdirectories by the nine steps of `PROOF_ARCHITECTURE.md`.
* **Benefit:** high. The dependency diagram becomes real, parallel builds get
  faster, and the development is easier to navigate.
* **Risk:** medium. No proof body changes, but instance and `simp`-set
  visibility, `open` and `section` variables may differ, and module paths change
  (`REFACTOR_MANIFEST.json`, `check_refactor.py`, `AxiomCheck.lean` and the docs
  refer to them). It would be a major reorganization.

## 4. Make `native_validation.py` merge recorded results

* **Now:** every run of `validation/native_validation.py` overwrites
  `validation/generated/native_results.json` with only that run's rows. A
  quick single-cap check therefore erases the recorded results table (now
  documented in `validation/VALIDATION_README.md`).
* **Proposal:** merge the new rows by `(dataset, cap, mode)` key, or write to a
  separate file unless `--record` is given.
* **Benefit/risk:** small benefit, low risk (testing script only).

## 5. Split very large proof modules

* **Now:** `Scheduling.lean` (2,212 lines), `InsertionInvariants.lean`
  (1,302), `ReplayPrefix.lean` (1,004), and several modules of 850–900 lines.
* **Proposal:** split them along their existing `/-! ## … -/` sections, for
  example schedule soundness and schedule completeness.
* **Benefit:** easier review. **Risk:** medium. Needs the same care with
  `section` variables and private lemmas, and adds modules to the chain
  (best done together with 3).

## 6. Package the post-critical invariants

* **Now:** the tombstone-compression, full-clearing and repeated-clearing
  proofs each thread `PreFacts`, `PostInv`, `TombSucc` and a relation
  (`GRel`/`FRel`/`RInv`) through the step lemmas (`sim_step`, `gstep`, `fstep`,
  `rclear_sim`). The setup lemmas (`critical_setup`, `critical_setup_gen`,
  `clear_setup`) and the re-setup lemmas (`online_resetup`, `rclear_resetup`)
  share their structure.
* **Proposal:** a structure `PostCritical pre T D0 b` bundling the basic-only
  facts, with one step lemma and one setup lemma, reused by all three
  simulations.
* **Benefit:** the common "simulation after a critical version" pattern
  becomes explicit, which also makes the mathematical narrative clearer.
* **Risk:** medium–high. It rewrites the statements of internal lemmas
  (not of the main theorems) and the proofs of the long simulation lemmas.

## 7. Rename `TaggedChar` → `InsertedChar`

* **Now:** recorded in `DESIGN_DECISIONS.md` as user-approved but pending. The
  abbreviation is used only in `StrongListSpec.lean`.
* **Proposal:** rename it, and keep `TaggedChar` as a deprecated alias.
* **Risk:** low technically, but it edits the specification file. For
  submission it is better if that file stays as reviewed.

## 8. Derive `BEq` from `DecidableEq` for `EventId`

* **Now:** `EventId` derives `DecidableEq` and `BEq` separately, so `==` is not
  automatically lawful. This is why the `*_beq_iff` lemmas of item 2 exist.
* **Proposal:** derive only `DecidableEq` (with the `instBEqOfDecidableEq`
  instance) or add a `LawfulBEq` instance.
* **Risk:** it changes the executable's `BEq` instance. The two instances are
  extensionally equal, but the change could break proofs that unfold the
  derived `BEq` and would need re-validation. It counts as a change to an
  executable definition, so it is listed here only and was not attempted.

## 9. Retire historical intermediate modules

* **Now:** `ConditionalSpec`, `RestrictedSpec`, `ReachablePrepareLaw`,
  `ReachableReplayLaw`, `ExecutableReplayBridge` and `RegressionSmoke` contain
  conditional theorems, reachable-state "laws" (some refuted), and compile-time
  smoke checks from earlier stages. Some are used downstream (the final theorem
  is assembled from `RestrictedSpec`'s conditional form).
* **Proposal:** move the unused parts into a `Proofs/History/` directory that
  is not imported by `EgWalker.Proofs`.
* **Benefit:** low. They document the proof route and the counterexamples.
  **Risk:** medium, since the parts that are used would have to be separated
  first. It is probably better to keep them and rely on the documentation.

## 10. Shorten the `Replay/` count chain

* **Now:** the longest remaining chain runs through the prepare-count modules
  `TargetValidity` → `IdentityTransport` → … → `RecordedDeletionTransitions`
  (about ten modules, each importing its predecessor) on the way to
  `ReachablePrepareLaw` and `WalkInvariant`. Unlike the old chain these imports
  are real: each module uses its predecessor.
* **Proposal:** check which lemmas of the intermediate modules
  `ReachablePrepareLaw` actually needs, and whether they could be proved from
  the earlier record invariants directly. `tools/refactor/sink.py`-style
  analysis (constants used per import edge) shows where.
* **Risk:** medium; it may need new proofs, not just moves.

## 11. Move executables defined in proof modules

* **Now:** `replayCompressedOnline` (`Tombstone/TombstoneOnline`),
  `replayFullClearing` (`Clearing/FullClearingSpec`) and
  `replayRepeatedClearing` (`Clearing/RepeatedFullClearing`) are executables
  defined inside proof modules, unlike the other optimizations in
  `EgWalker/Optimized.lean`.
* **Proposal:** move the definitions, unchanged, next to the other executables.
  This separates the implementation from its proofs.
* **Risk:** low (definition bodies unchanged, checked by fingerprint), but it
  changes the module of an executable.

## Repository items to consider (not code)

* The development repository's `handoff/` snapshot and the optional
  visualization outside the Lake project are not part of the submission
  archive.
* `validation/data/` holds about 24 MB of the authors' traces (C2 is 19 MB).
  `validation/fetch_sources.py` can download C2 again, so the traces could be
  fetched instead of shipped. Check their license first (`THIRD_PARTY_NOTICES.md`).
* `REFACTOR_MANIFEST.json` and `validation/check_refactor.py` describe the
  November 25 file consolidation. They still pass and are kept as the
  consolidation record.
