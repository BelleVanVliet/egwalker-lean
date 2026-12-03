import EgWalker.Proofs.Basic.EventIdLemmas
import EgWalker.Proofs.Replay.CountArithmetic

/-!
# ScopedCountInvariants

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Whole-state correctness for a one-count advance

The target's expected count increases by exactly one.
The actual target counter also increases by one.

All other items must satisfy the unaffected-item
transport conditions from the partition theorem.

No new axioms or sorry declarations.
-/

theorem advanceTarget_preserves_whole_count_invariant
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldTarget newTarget : MergeItem)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (holdTarget :
      oldTarget ∈ before.items)
    (hid :
      newTarget.id = oldTarget.id)
    (hrecords :
      after.deletions = before.deletions)
    (hupdate :
      newTarget.prepareCount =
        oldTarget.prepareCount + 1)
    (hdelta :
      expectedPrepareCount before newVersion oldTarget =
        expectedPrepareCount before oldVersion oldTarget + 1)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = oldTarget.id →
        item = newTarget)
    (hother :
      ∀ item, item ∈ after.items →
        item.id ≠ oldTarget.id →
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

  have htargetCorrect :
      newTarget.prepareCount =
        expectedPrepareCount after newVersion newTarget :=
    deletion_advance_target_count_correct
      before after oldVersion newVersion
      oldTarget newTarget
      (hbefore oldTarget holdTarget)
      hupdate hid hrecords hdelta

  apply countInvariant_from_target_partition
    before after oldVersion newVersion
    oldTarget.id hbefore hrecords

  · intro item hmem hitemId
    have heq : item = newTarget :=
      htarget item hmem hitemId
    rw [heq]
    exact htargetCorrect

  · exact hother


/-!
# Whole-state correctness for a one-count retreat

The target's expected count decreases by exactly one.
The executable target count decreases by the same amount.

Together with unaffected-item transport, this proves
the entire post-retreat prepare-count invariant.

No new axioms or sorry declarations.
-/

theorem retreatTarget_preserves_whole_count_invariant
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldTarget newTarget : MergeItem)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (holdTarget :
      oldTarget ∈ before.items)
    (hid :
      newTarget.id = oldTarget.id)
    (hrecords :
      after.deletions = before.deletions)
    (hupdate :
      oldTarget.prepareCount =
        newTarget.prepareCount + 1)
    (hdelta :
      expectedPrepareCount before oldVersion oldTarget =
        expectedPrepareCount before newVersion oldTarget + 1)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = oldTarget.id →
        item = newTarget)
    (hother :
      ∀ item, item ∈ after.items →
        item.id ≠ oldTarget.id →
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

  have htargetCorrect :
      newTarget.prepareCount =
        expectedPrepareCount after newVersion newTarget :=
    deletion_retreat_target_count_correct
      before after oldVersion newVersion
      oldTarget newTarget
      (hbefore oldTarget holdTarget)
      hupdate hid hrecords hdelta

  apply countInvariant_from_target_partition
    before after oldVersion newVersion
    oldTarget.id hbefore hrecords

  · intro item hmem hitemId
    have heq : item = newTarget :=
      htarget item hmem hitemId
    rw [heq]
    exact htargetCorrect

  · exact hother


/-!
# Target-scoped deletion-count stability

Only deletion records targeting a particular item
can contribute to that item's expected prepare count.

A version transition may change other deletion IDs
without affecting this item's filtered records.

No new axioms or sorry declarations.
-/

theorem countFilter_stable_for_target
    (records : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (target : EventId)
    (hstable :
      ∀ record, record ∈ records →
        record.targetId = target →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    records.filter (fun record =>
      oldVersion.contains record.deletionId &&
        (record.targetId == target)) =
    records.filter (fun record =>
      newVersion.contains record.deletionId &&
        (record.targetId == target)) := by

  induction records with
  | nil =>
      rfl

  | cons record rest ih =>
      have htail :
          ∀ r, r ∈ rest →
            r.targetId = target →
            oldVersion.contains r.deletionId =
              newVersion.contains r.deletionId := by
        intro r hr hid
        exact hstable r
          (List.mem_cons.mpr (Or.inr hr)) hid

      have hrest := ih htail

      by_cases hid : record.targetId = target

      · have hhead :
            oldVersion.contains record.deletionId =
              newVersion.contains record.deletionId :=
          hstable record
            (List.mem_cons.mpr (Or.inl rfl)) hid
        simp [List.filter_cons, hid, hhead, hrest]

      · have hfalse :
            (record.targetId == target) = false := by
          cases hbeq : (record.targetId == target) with
          | false =>
              rfl
          | true =>
              have heq : record.targetId = target :=
                eventId_beq_implies_eq
                  record.targetId target hbeq
              exact False.elim (hid heq)
        simp [hfalse, hrest]


/-!
# Target-scoped expected-count stability

Expected count is unchanged when:
* the item's own insertion membership agrees;
* every deletion targeting that item has the same
  membership in the two causal versions.

Other deletion events may change membership freely.

No new axioms or sorry declarations.
-/

theorem expectedCount_stable_for_target
    (state : MergeState)
    (oldVersion newVersion : List EventId)
    (item : MergeItem)
    (hitem :
      oldVersion.contains item.id =
        newVersion.contains item.id)
    (hdeletions :
      ∀ record, record ∈ state.deletions →
        record.targetId = item.id →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    expectedPrepareCount state oldVersion item =
      expectedPrepareCount state newVersion item := by

  have hfilter :=
    countFilter_stable_for_target
      state.deletions oldVersion newVersion
      item.id hdeletions

  unfold expectedPrepareCount
  rw [hitem, hfilter]

theorem expectedCount_stable_for_other_target
    (state : MergeState)
    (oldVersion newVersion : List EventId)
    (item : MergeItem)
    (changedTarget : EventId)
    (hitem :
      oldVersion.contains item.id =
        newVersion.contains item.id)
    (hother : item.id != changedTarget)
    (honlyChanged :
      ∀ record, record ∈ state.deletions →
        record.targetId != changedTarget →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    expectedPrepareCount state oldVersion item =
      expectedPrepareCount state newVersion item := by

  apply expectedCount_stable_for_target
    state oldVersion newVersion item hitem

  intro record hrecord htarget

  have hnotChanged :
      record.targetId != changedTarget := by
    rw [htarget]
    exact hother

  exact honlyChanged record hrecord hnotChanged


/-!
# A one-record replacement preserves unrelated items

When List.map replaces an item with a particular ID,
every resulting item having a different ID must have
come unchanged from the original list.

No new axioms or sorry declarations.
-/

theorem mapReplacement_preserves_other_items
    (items after : MergeItems)
    (target : EventId)
    (replacement : MergeItem)
    (hid : replacement.id = target)
    (hshape :
      after =
        items.map (fun item =>
          if item.id == target then replacement else item))
    (item : MergeItem)
    (hmem : item ∈ after)
    (hother : item.id ≠ target) :
    item ∈ items := by

  rw [hshape] at hmem

  obtain ⟨old, hold, heq⟩ :=
    List.mem_map.mp hmem

  by_cases hselected : (old.id == target) = true

  · have hreplace : replacement = item := by
      simpa [hselected] using heq

    have htarget : item.id = target := by
      rw [← hreplace]
      exact hid

    exact False.elim (hother htarget)

  · have hsame : old = item := by
      simpa [hselected] using heq

    rw [← hsame]
    exact hold

theorem mapReplacement_preserves_other_counts
    (items after : MergeItems)
    (target : EventId)
    (replacement : MergeItem)
    (hid : replacement.id = target)
    (hshape :
      after =
        items.map (fun item =>
          if item.id == target then replacement else item))
    (item : MergeItem)
    (hmem : item ∈ after)
    (hother : item.id ≠ target) :
    ∃ old,
      old ∈ items ∧
      old = item ∧
      old.prepareCount = item.prepareCount := by

  have hold :=
    mapReplacement_preserves_other_items
      items after target replacement hid
      hshape item hmem hother

  exact ⟨item, hold, rfl, rfl⟩


/-!
# Whole-state count correctness with scoped assumptions

Unlike the earlier partition lemma, this result
does NOT require all deletion records to preserve
their causal-version membership.

Only records targeting each unaffected item matter.

No new axioms or sorry declarations.
-/

theorem countInvariant_from_scoped_partition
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
        item ∈ before.items ∧
        oldVersion.contains item.id =
          newVersion.contains item.id ∧
        (∀ record, record ∈ before.deletions →
          record.targetId = item.id →
          oldVersion.contains record.deletionId =
            newVersion.contains record.deletionId)) :
    PrepareStateMatchesVersion after newVersion := by

  intro item hmem

  by_cases hid : item.id = target

  · exact htarget item hmem hid

  · obtain ⟨hold, hversion, hdeletions⟩ :=
      hother item hmem hid

    have hcorrect :=
      hbefore item hold

    have hstable :=
      expectedCount_stable_for_target
        before oldVersion newVersion
        item hversion hdeletions

    have htransport :=
      expectedCount_same_records_and_id
        before after newVersion item item
        hrecords rfl

    calc
      item.prepareCount =
          expectedPrepareCount before oldVersion item :=
        hcorrect
      _ = expectedPrepareCount before newVersion item :=
        hstable
      _ = expectedPrepareCount after newVersion item :=
        htransport.symm


/-!
# Whole-state correctness for a scoped deletion advance

The target counter increases by one.

All other items retain their original records and
have unchanged expected counts under the target-
scoped membership condition.

This is stronger than the previous global-membership
bridge: the transitioned deletion is allowed to
change causal-version membership.

No new axioms or sorry declarations.
-/

theorem advanceDeletion_preserves_scoped_counts
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldTarget newTarget : MergeItem)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (holdTarget :
      oldTarget ∈ before.items)
    (hid :
      newTarget.id = oldTarget.id)
    (hrecords :
      after.deletions = before.deletions)
    (hupdate :
      newTarget.prepareCount =
        oldTarget.prepareCount + 1)
    (hdelta :
      expectedPrepareCount before newVersion oldTarget =
        expectedPrepareCount before oldVersion oldTarget + 1)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = oldTarget.id →
        item = newTarget)
    (hother :
      ∀ item, item ∈ after.items →
        item.id ≠ oldTarget.id →
        item ∈ before.items ∧
        oldVersion.contains item.id =
          newVersion.contains item.id ∧
        (∀ record, record ∈ before.deletions →
          record.targetId = item.id →
          oldVersion.contains record.deletionId =
            newVersion.contains record.deletionId)) :
    PrepareStateMatchesVersion after newVersion := by

  have htargetCorrect :
      newTarget.prepareCount =
        expectedPrepareCount after newVersion newTarget :=
    deletion_advance_target_count_correct
      before after oldVersion newVersion
      oldTarget newTarget
      (hbefore oldTarget holdTarget)
      hupdate hid hrecords hdelta

  apply countInvariant_from_scoped_partition
    before after oldVersion newVersion
    oldTarget.id hbefore hrecords

  · intro item hmem hitemId
    have heq : item = newTarget :=
      htarget item hmem hitemId
    rw [heq]
    exact htargetCorrect

  · exact hother

theorem retreatDeletion_preserves_scoped_counts
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (oldTarget newTarget : MergeItem)
    (hbefore :
      PrepareStateMatchesVersion before oldVersion)
    (holdTarget :
      oldTarget ∈ before.items)
    (hid :
      newTarget.id = oldTarget.id)
    (hrecords :
      after.deletions = before.deletions)
    (hupdate :
      oldTarget.prepareCount =
        newTarget.prepareCount + 1)
    (hdelta :
      expectedPrepareCount before oldVersion oldTarget =
        expectedPrepareCount before newVersion oldTarget + 1)
    (htarget :
      ∀ item, item ∈ after.items →
        item.id = oldTarget.id →
        item = newTarget)
    (hother :
      ∀ item, item ∈ after.items →
        item.id ≠ oldTarget.id →
        item ∈ before.items ∧
        oldVersion.contains item.id =
          newVersion.contains item.id ∧
        (∀ record, record ∈ before.deletions →
          record.targetId = item.id →
          oldVersion.contains record.deletionId =
            newVersion.contains record.deletionId)) :
    PrepareStateMatchesVersion after newVersion := by

  have htargetCorrect :
      newTarget.prepareCount =
        expectedPrepareCount after newVersion newTarget :=
    deletion_retreat_target_count_correct
      before after oldVersion newVersion
      oldTarget newTarget
      (hbefore oldTarget holdTarget)
      hupdate hid hrecords hdelta

  apply countInvariant_from_scoped_partition
    before after oldVersion newVersion
    oldTarget.id hbefore hrecords

  · intro item hmem hitemId
    have heq : item = newTarget :=
      htarget item hmem hitemId
    rw [heq]
    exact htargetCorrect

  · exact hother

end EgWalker
