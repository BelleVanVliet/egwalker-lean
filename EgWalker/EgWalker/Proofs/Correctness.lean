import EgWalker.Proofs.Fugue.InsertionTraversal
import EgWalker.Proofs.Spec.NonVacuity
import EgWalker.Proofs.Spec.SpecTransfer

/-!
# Main correctness theorem

The original statement `egWalker_satisfies_strong_list_spec` is now proved
for the executable Eg-walker replay. `egWalkerReplay` was previously an
`opaque` placeholder; it is now defined as the executable `egWalkerReplayTotal`
(`replayEgWalkerTagged` with `[]` on failure). For structurally valid graphs,
`ValidEventGraph egWalkerReplay` holds exactly when replay succeeds
(`egWalkerReplay_valid_iff_succeeds`), so the specification never sees the
default. See PROOF_AUDIT.md.
-/
namespace EgWalker
-- ============================================================
-- 3. Main correctness theorem
-- ============================================================

/-- The Eg-walker replay function the specification is stated about: the
    executable replay engine. -/
def egWalkerReplay : EventGraph → TaggedDocument := egWalkerReplayTotal

/--
**MAIN CORRECTNESS THEOREM.** Eg-walker's executable replay satisfies the
strong list specification. Proved from `egWalker_strong_list_spec`.
-/
theorem egWalker_satisfies_strong_list_spec :
    StrongListSpec egWalkerReplay :=
  egWalker_strong_list_spec

/-- **Specification transfer for an optimized executable.** If an executable's
    tagged document agrees with the basic replay's on every structurally valid
    graph, *as an `Option`* (so failure agrees too), then its total wrapper
    satisfies the strong list specification. Every optimization corollary
    (`egWalker{Fast,OptMemo,Online,FullClearing,RepeatedClearing}_…`) is an
    instance; the transfer itself is `strongListSpec_of_agree`. -/
theorem strongListSpec_of_tagged_eq (replay : EventGraph → Option TaggedDocument)
    (h : ∀ G, StructurallyValid G → replayEgWalkerTagged G = replay G) :
    StrongListSpec (fun G => (replay G).getD []) := by
  apply strongListSpec_of_agree egWalkerReplay _ _ egWalker_satisfies_strong_list_spec
  intro G hv
  show (replayEgWalkerTagged G).getD [] = _
  rw [h G hv]

/-! ## The total wrapper never hides a failure on valid graphs -/

/-- **The restriction law holds unconditionally.** -/
theorem restrictionLaw_holds : RestrictionLaw :=
  restrictionLaw_of_insertionSwapLaw
    (insertionSwapLaw_of_canonical
      (canonical_of_traversal (traversalInvariant_of_step insertionTraversalStep_holds)))

theorem restrictsBelow_of_valid (X : EventGraph) (hX : StructurallyValid X) : RestrictsBelow X :=
  fun Z Y sZ hZ hY hrun =>
    restrictionLaw_holds Z Y sZ (closedSub_structurallyValid X Z hX hZ) hY hrun

/-- On a structurally valid graph, validity for the specification is exactly
    successful executable replay. Hence the `[]` default inside
    `egWalkerReplay` is never used on the graphs the specification covers. -/
theorem egWalkerReplay_valid_iff_succeeds (X : EventGraph) (hX : StructurallyValid X) :
    ValidEventGraph egWalkerReplay X ↔ ∃ s, replayEgWalkerState X = some s :=
  validEventGraph_iff_replay_succeeds X (restrictsBelow_of_valid X hX) hX


/-! ## Where the originally planned properties are proved

The original skeleton of this file listed three planned properties. All three
are now machine-checked elsewhere:

* *Deletion correctness under concurrency* (a deletion resolves, in the
  prepare state, to the insertion the author saw): `resolveDeletion_target_correct`
  and the walk invariant `WalkInvariant` (`Proofs/WalkInvariant/ReplayWalkInvariant.lean`),
  which feed `CorrectElements` in `egWalker_satisfies_strong_list_spec`.
* *Retreat and advance correctness* (the prepare state reconstructs the
  author's causal context): `walk_prepare_count_law`
  (`Proofs/WalkInvariant/ReplayWalkInvariant.lean`), `prepare_succeeds`
  (`Proofs/WalkInvariant/ReplaySuccess.lean`) and `prepare_reconstruction`
  (`Proofs/Spec/RestrictionLaw.lean`).
* *Temporary state discarding at critical versions*: `optimized_replay_eq`
  (history clearing), `online_document_eq` (tombstone-run compression),
  `cleared_document_eq'` and `repeatedClearing_document_eq` (full tombstone
  clearing). See `PROOF_ARCHITECTURE.md`.
-/

end EgWalker
