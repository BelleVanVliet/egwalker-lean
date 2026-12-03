import EgWalker.Proofs.Replay.CountTransitionLaws

/-!
# CountArithmetic

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Adding one deletion contribution

Suppose the deletion-record list consists of a
distinguished record followed by other records.

If a version change activates the distinguished
record and leaves every other record's contribution
unchanged, its target's expected count increases by 1.

No new axioms or sorry declarations.
-/

theorem deletion_filter_adds_one
    (record : RecordedDeletion)
    (rest : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (target : EventId)
    (hnew :
      (newVersion.contains record.deletionId &&
        (record.targetId == target)) = true)
    (hold :
      (oldVersion.contains record.deletionId &&
        (record.targetId == target)) = false)
    (hrest :
      rest.filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == target)) =
      rest.filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == target))) :
    ((record :: rest).filter (fun r =>
      newVersion.contains r.deletionId &&
        (r.targetId == target))).length =
    ((record :: rest).filter (fun r =>
      oldVersion.contains r.deletionId &&
        (r.targetId == target))).length + 1 := by

  have hnewLength :
      ((record :: rest).filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == target))).length =
      (rest.filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == target))).length + 1 := by
    simp [hnew]

  have holdLength :
      ((record :: rest).filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == target))).length =
      (rest.filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == target))).length := by
    simp [hold]

  rw [hnewLength, holdLength]
  rw [hrest]

theorem expectedCount_adds_deletion_contribution
    (state : MergeState)
    (record : RecordedDeletion)
    (rest : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (item : MergeItem)
    (hrecords :
      state.deletions = record :: rest)
    (hpresentOld :
      oldVersion.contains item.id = true)
    (hpresentNew :
      newVersion.contains item.id = true)
    (hnew :
      (newVersion.contains record.deletionId &&
        (record.targetId == item.id)) = true)
    (hold :
      (oldVersion.contains record.deletionId &&
        (record.targetId == item.id)) = false)
    (hrest :
      rest.filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == item.id)) =
      rest.filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == item.id))) :
    expectedPrepareCount state newVersion item =
      expectedPrepareCount state oldVersion item + 1 := by

  have hlength :=
    deletion_filter_adds_one
      record rest oldVersion newVersion item.id
      hnew hold hrest

  simp only [expectedPrepareCount, hpresentOld,
    hpresentNew, ↓reduceIte]
  rw [hrecords]
  omega


/-!
# Removing one deletion contribution

This is the converse of the preceding count equation.

When the selected deletion stops contributing, its
target's expected count decreases by one.

No new axioms or sorry declarations.
-/

theorem expectedCount_removes_deletion_contribution
    (state : MergeState)
    (record : RecordedDeletion)
    (rest : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (item : MergeItem)
    (hrecords :
      state.deletions = record :: rest)
    (hpresentOld :
      oldVersion.contains item.id = true)
    (hpresentNew :
      newVersion.contains item.id = true)
    (hold :
      (oldVersion.contains record.deletionId &&
        (record.targetId == item.id)) = true)
    (hnew :
      (newVersion.contains record.deletionId &&
        (record.targetId == item.id)) = false)
    (hrest :
      rest.filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == item.id)) =
      rest.filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == item.id))) :
    expectedPrepareCount state oldVersion item =
      expectedPrepareCount state newVersion item + 1 := by

  have hrestReverse :
      rest.filter (fun r =>
        newVersion.contains r.deletionId &&
          (r.targetId == item.id)) =
      rest.filter (fun r =>
        oldVersion.contains r.deletionId &&
          (r.targetId == item.id)) :=
    hrest.symm

  exact expectedCount_adds_deletion_contribution
    state record rest newVersion oldVersion item
    hrecords hpresentNew hpresentOld
    hold hnew hrestReverse


/-!
# Connect expected-count changes to actual counter updates

These theorems combine:
* the deletion-contribution equations;
* actual count changes;
* the previous prepare-count invariant.

They apply to the affected target item. Proving the
corresponding unchanged-count equation for all other
items will complete the transition-wide result.

No new axioms or sorry declarations.
-/

theorem deletion_advance_target_count_correct
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldItem newItem : MergeItem)
    (hcorrect :
      oldItem.prepareCount =
        expectedPrepareCount before oldVersion oldItem)
    (hupdate :
      newItem.prepareCount =
        oldItem.prepareCount + 1)
    (hidentity :
      newItem.id = oldItem.id)
    (hrecords :
      after.deletions = before.deletions)
    (hdelta :
      expectedPrepareCount before newVersion oldItem =
        expectedPrepareCount before oldVersion oldItem + 1) :
    newItem.prepareCount =
      expectedPrepareCount after newVersion newItem := by

  have hsame :
      expectedPrepareCount after newVersion newItem =
        expectedPrepareCount before newVersion oldItem := by
    simp [expectedPrepareCount, hidentity, hrecords]

  omega

theorem deletion_retreat_target_count_correct
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldItem newItem : MergeItem)
    (hcorrect :
      oldItem.prepareCount =
        expectedPrepareCount before oldVersion oldItem)
    (hupdate :
      oldItem.prepareCount =
        newItem.prepareCount + 1)
    (hidentity :
      newItem.id = oldItem.id)
    (hrecords :
      after.deletions = before.deletions)
    (hdelta :
      expectedPrepareCount before oldVersion oldItem =
        expectedPrepareCount before newVersion oldItem + 1) :
    newItem.prepareCount =
      expectedPrepareCount after newVersion newItem := by

  have hsame :
      expectedPrepareCount after newVersion newItem =
        expectedPrepareCount before newVersion oldItem := by
    simp [expectedPrepareCount, hidentity, hrecords]

  omega


/-!
# Expected-count transport across states

Expected counts depend on:
1. the item's ID;
2. the deletion-record list;
3. the represented causal version.

Other fields of the item do not affect the result.

No new axioms or sorry declarations.
-/

theorem expectedCount_same_records_and_id
    (before after : MergeState)
    (version : List EventId)
    (oldItem newItem : MergeItem)
    (hrecords :
      after.deletions = before.deletions)
    (hid :
      newItem.id = oldItem.id) :
    expectedPrepareCount after version newItem =
      expectedPrepareCount before version oldItem := by
  simp [expectedPrepareCount, hrecords, hid]

theorem expectedCount_transport_versions
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldItem newItem : MergeItem)
    (hrecords :
      after.deletions = before.deletions)
    (hid :
      newItem.id = oldItem.id)
    (hitem :
      oldVersion.contains oldItem.id =
        newVersion.contains oldItem.id)
    (hdeletions :
      ∀ record, record ∈ before.deletions →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    expectedPrepareCount after newVersion newItem =
      expectedPrepareCount before oldVersion oldItem := by
  calc
    expectedPrepareCount after newVersion newItem =
        expectedPrepareCount before newVersion oldItem :=
      expectedCount_same_records_and_id
        before after newVersion oldItem newItem
        hrecords hid
    _ = expectedPrepareCount before oldVersion oldItem :=
      (expectedCount_stable_under_membership
        before oldVersion newVersion oldItem
        hitem hdeletions).symm


/-!
# Correctness of an unaffected item

An item whose ID and prepare count are unchanged
remains correct when its expected count is unchanged.

This is the per-item obligation for all characters
other than the transition target.

No new axioms or sorry declarations.
-/

theorem unchangedItem_preserves_expected_count
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldItem newItem : MergeItem)
    (hcorrect :
      oldItem.prepareCount =
        expectedPrepareCount before oldVersion oldItem)
    (hcount :
      newItem.prepareCount =
        oldItem.prepareCount)
    (hid :
      newItem.id = oldItem.id)
    (hrecords :
      after.deletions = before.deletions)
    (hitem :
      oldVersion.contains oldItem.id =
        newVersion.contains oldItem.id)
    (hdeletions :
      ∀ record, record ∈ before.deletions →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    newItem.prepareCount =
      expectedPrepareCount after newVersion newItem := by
  calc
    newItem.prepareCount =
        oldItem.prepareCount := hcount
    _ = expectedPrepareCount before oldVersion oldItem :=
      hcorrect
    _ = expectedPrepareCount after newVersion newItem :=
      (expectedCount_transport_versions
        before after oldVersion newVersion
        oldItem newItem
        hrecords hid hitem hdeletions).symm


/-!
# Whole-state count correctness by target partition

A transition changes the count of one target item.

To establish the entire prepare-state invariant:
* prove the target's resulting count;
* prove all other items transport their old counts.

This theorem combines those cases into the complete
PrepareStateMatchesVersion predicate.

No new axioms or sorry declarations.
-/

theorem countInvariant_from_target_partition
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
    (hother :
      ∀ item, item ∈ after.items →
        item.id ≠ target →
        ∃ oldItem,
          oldItem ∈ before.items ∧
          oldItem.id = item.id ∧
          oldItem.prepareCount = item.prepareCount ∧
          oldVersion.contains oldItem.id =
            newVersion.contains oldItem.id ∧
          (∀ record, record ∈ before.deletions →
            oldVersion.contains record.deletionId =
              newVersion.contains record.deletionId)) :
    PrepareStateMatchesVersion after newVersion := by
  intro item hmem

  by_cases htargetId : item.id = target

  · exact htarget item hmem htargetId

  · obtain ⟨oldItem, hold, hid, hcount,
      hversion, hdeletions⟩ :=
      hother item hmem htargetId

    exact unchangedItem_preserves_expected_count
      before after oldVersion newVersion
      oldItem item
      (hbefore oldItem hold)
      hcount.symm hid.symm hrecords
      hversion hdeletions

end EgWalker
