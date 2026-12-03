import EgWalker.Proofs.Replay.RecordedDeletionTransitions

/-!
# AppliedTransitionCounts

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Count update for the actual causal retreat operation

The deletion branch of retreatAppliedEvent uses the
recorded target and decrements only that target's
prepare count.

No new axioms or sorry declarations.
-/

theorem retreatAppliedDeletion_count_update
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hrun :
      retreatAppliedEvent before
        { id := id, parents := parents,
          op := .delete index } = some after) :
    ∃ target original,
      recordedDeletionTarget before id = some target ∧
      original.id = target ∧
      original ∈ before.items ∧
      original.prepareCount >= 2 ∧
      after.items =
        before.items.map (fun item =>
          if item.id == target then
            { original with
              prepareCount := original.prepareCount - 1 }
          else item) ∧
      after.deletions = before.deletions := by

  have hrecorded :
      retreatRecordedDeletion before id = some after := by
    simpa [retreatAppliedEvent] using hrun

  exact recordedRetreat_count_update
    before after id hrecorded


/-!
# Count update for the actual causal advance operation

The deletion branch of advanceAppliedEvent restores
one contribution to the recorded insertion target.

No new axioms or sorry declarations.
-/

theorem advanceAppliedDeletion_count_update
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hrun :
      advanceAppliedEvent before
        { id := id, parents := parents,
          op := .delete index } = some after) :
    ∃ target original,
      recordedDeletionTarget before id = some target ∧
      original.id = target ∧
      original ∈ before.items ∧
      original.prepareCount > 0 ∧
      after.items =
        before.items.map (fun item =>
          if item.id == target then
            { original with
              prepareCount := original.prepareCount + 1 }
          else item) ∧
      after.deletions = before.deletions := by

  have hrecorded :
      advanceRecordedDeletion before id = some after := by
    simpa [advanceAppliedEvent] using hrun

  exact recordedAdvance_count_update
    before after id hrecorded


/-!
# Whole-state invariant from a scoped transition

The target item is handled separately.
For every other item, we use:
- preservation of the item;
- stability of insertion-version membership;
- stability of relevant deletion-version membership.

No axioms or sorry declarations.
-/

theorem scopedTransition_preserves_countInvariant
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (target : EventId)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (hrecords :
      after.deletions = before.deletions)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = target →
        item.prepareCount =
          expectedPrepareCount after newVersion item)
    (hotherItems :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        item ∈ before.items)
    (hotherVersions :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        oldVersion.contains item.id =
          newVersion.contains item.id)
    (hotherDeletions :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    PrepareStateMatchesVersion after newVersion := by

  apply countInvariant_from_scoped_partition
    before after oldVersion newVersion target
    hbefore hrecords htarget

  intro item hmem hother

  refine ⟨
    hotherItems item hmem hother,
    hotherVersions item hmem hother,
    ?_⟩

  intro record hrecord hrecordTarget

  apply hotherDeletions record hrecord

  intro hchanged
  apply hother
  exact hrecordTarget.symm.trans hchanged


/-!
# Scoped invariant for recorded deletion retreat

The executable transition supplies item preservation
and unchanged deletion records.

Causal-version stability and target correctness are
explicit remaining hypotheses.
-/

theorem recordedRetreat_preserves_scoped_invariant
    (before after : MergeState)
    (deletionId target : EventId)
    (oldVersion newVersion : List EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after)
    (hlookup :
      recordedDeletionTarget before deletionId =
        some target)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = target →
        item.prepareCount =
          expectedPrepareCount after newVersion item)
    (hotherVersions :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        oldVersion.contains item.id =
          newVersion.contains item.id)
    (hotherDeletions :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    PrepareStateMatchesVersion after newVersion := by

  obtain ⟨resolved, hresolved, hotherItems⟩ :=
    recordedRetreat_preserves_other_items
      before after deletionId hrun

  rw [hlookup] at hresolved
  cases hresolved

  obtain ⟨_, _, _, _, _, hrecords⟩ :=
    recordedRetreat_execution_shape
      before after deletionId hrun

  exact scopedTransition_preserves_countInvariant
    before after oldVersion newVersion target
    hbefore hrecords htarget
    hotherItems hotherVersions hotherDeletions


/-!
# Scoped invariant for recorded deletion advance

As with retreat, the executable operation supplies
structural preservation. Version conditions remain
explicit until discharged by causal scheduling.
-/

theorem recordedAdvance_preserves_scoped_invariant
    (before after : MergeState)
    (deletionId target : EventId)
    (oldVersion newVersion : List EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after)
    (hlookup :
      recordedDeletionTarget before deletionId =
        some target)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = target →
        item.prepareCount =
          expectedPrepareCount after newVersion item)
    (hotherVersions :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        oldVersion.contains item.id =
          newVersion.contains item.id)
    (hotherDeletions :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    PrepareStateMatchesVersion after newVersion := by

  obtain ⟨resolved, hresolved, hotherItems⟩ :=
    recordedAdvance_preserves_other_items
      before after deletionId hrun

  rw [hlookup] at hresolved
  cases hresolved

  obtain ⟨_, _, _, _, _, hrecords⟩ :=
    recordedAdvance_execution_shape
      before after deletionId hrun

  exact scopedTransition_preserves_countInvariant
    before after oldVersion newVersion target
    hbefore hrecords htarget
    hotherItems hotherVersions hotherDeletions


/-!
# Scoped count invariant for causal deletion retreat

This theorem is expressed directly in terms of
retreatAppliedEvent, the executable transition used
by changePrepareVersion.
-/

theorem retreatAppliedDeletion_preserves_scoped_invariant
    (before after : MergeState)
    (id target : EventId)
    (parents oldVersion newVersion : List EventId)
    (index : Nat)
    (hrun :
      retreatAppliedEvent before
        { id := id, parents := parents,
          op := .delete index } = some after)
    (hlookup :
      recordedDeletionTarget before id = some target)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = target →
        item.prepareCount =
          expectedPrepareCount after newVersion item)
    (hotherVersions :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        oldVersion.contains item.id =
          newVersion.contains item.id)
    (hotherDeletions :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    PrepareStateMatchesVersion after newVersion := by

  have hrecorded :
      retreatRecordedDeletion before id =
        some after := by
    simpa [retreatAppliedEvent] using hrun

  exact recordedRetreat_preserves_scoped_invariant
    before after id target oldVersion newVersion
    hrecorded hlookup hbefore htarget
    hotherVersions hotherDeletions


/-!
# Scoped count invariant for causal deletion advance

The theorem connects advanceAppliedEvent directly
to the global prepare-count invariant.

No axioms or sorry declarations.
-/

theorem advanceAppliedDeletion_preserves_scoped_invariant
    (before after : MergeState)
    (id target : EventId)
    (parents oldVersion newVersion : List EventId)
    (index : Nat)
    (hrun :
      advanceAppliedEvent before
        { id := id, parents := parents,
          op := .delete index } = some after)
    (hlookup :
      recordedDeletionTarget before id = some target)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = target →
        item.prepareCount =
          expectedPrepareCount after newVersion item)
    (hotherVersions :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        oldVersion.contains item.id =
          newVersion.contains item.id)
    (hotherDeletions :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    PrepareStateMatchesVersion after newVersion := by

  have hrecorded :
      advanceRecordedDeletion before id =
        some after := by
    simpa [advanceAppliedEvent] using hrun

  exact recordedAdvance_preserves_scoped_invariant
    before after id target oldVersion newVersion
    hrecorded hlookup hbefore htarget
    hotherVersions hotherDeletions

end EgWalker
