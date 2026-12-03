import EgWalker.Proofs.Replay.DeletionAndReplaySteps
import EgWalker.Proofs.Replay.ScopedCountInvariants

/-!
# RecordedDeletionTransitions

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Successful recorded-deletion retreat

A successful retreat:
1. locates the stored deletion target;
2. retreats the corresponding insertion count;
3. preserves the deletion-record list.

No new axioms or sorry declarations.
-/

theorem recordedRetreat_execution_shape
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after) :
    ∃ target items,
      recordedDeletionTarget before deletionId =
        some target ∧
      retreatDeletion before.items target =
        some items ∧
      after.items = items ∧
      after.deletions = before.deletions := by

  cases htarget :
      recordedDeletionTarget before deletionId with

  | none =>
      simp [retreatRecordedDeletion, htarget] at hrun

  | some target =>
      cases hitems :
          retreatDeletion before.items target with

      | none =>
          simp [retreatRecordedDeletion,
            htarget, hitems] at hrun

      | some items =>
          have hout :
              ({ before with items := items } :
                MergeState) = after := by
            simpa [retreatRecordedDeletion,
              htarget, hitems] using hrun

          cases hout
          exact ⟨target, items,
            rfl, hitems, rfl, rfl⟩


/-!
# Successful recorded-deletion advance

Advancing a deletion restores its contribution
without creating another deletion record.

No new axioms or sorry declarations.
-/

theorem recordedAdvance_execution_shape
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after) :
    ∃ target items,
      recordedDeletionTarget before deletionId =
        some target ∧
      advanceDeletion before.items target =
        some items ∧
      after.items = items ∧
      after.deletions = before.deletions := by

  cases htarget :
      recordedDeletionTarget before deletionId with

  | none =>
      simp [advanceRecordedDeletion, htarget] at hrun

  | some target =>
      cases hitems :
          advanceDeletion before.items target with

      | none =>
          simp [advanceRecordedDeletion,
            htarget, hitems] at hrun

      | some items =>
          have hout :
              ({ before with items := items } :
                MergeState) = after := by
            simpa [advanceRecordedDeletion,
              htarget, hitems] using hrun

          cases hout
          exact ⟨target, items,
            rfl, hitems, rfl, rfl⟩


/-!
# Exact item-list update for recorded retreat

The executable operation decrements the target's
prepare count by one, replacing only the item
whose ID matches that target.

No new axioms or sorry declarations.
-/

theorem recordedRetreat_exact_map
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after) :
    ∃ target item,
      recordedDeletionTarget before deletionId =
        some target ∧
      findMergeItem before.items target =
        some item ∧
      after.items =
        before.items.map (fun x =>
          if x.id == item.id then
            { item with
              prepareCount := item.prepareCount - 1 }
          else x) ∧
      after.deletions = before.deletions := by

  obtain ⟨target, items,
    htarget, hretreat, hitems, hrecords⟩ :=
    recordedRetreat_execution_shape
      before after deletionId hrun

  cases hfind :
      findMergeItem before.items target with

  | none =>
      simp [retreatDeletion, hfind] at hretreat

  | some item =>
      have hmap :
          items =
            before.items.map (fun x =>
              if x.id == item.id then
                { item with
                  prepareCount :=
                    item.prepareCount - 1 }
              else x) :=
        retreatDeletion_exact_update
          before.items items target item
          hfind hretreat

      exact ⟨target, item, htarget, hfind,
        hitems.trans hmap, hrecords⟩


/-!
# Exact item-list update for recorded advance

The executable operation increments the target's
prepare count by one, leaving all other items
unchanged.

No new axioms or sorry declarations.
-/

theorem recordedAdvance_exact_map
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after) :
    ∃ target item,
      recordedDeletionTarget before deletionId =
        some target ∧
      findMergeItem before.items target =
        some item ∧
      after.items =
        before.items.map (fun x =>
          if x.id == item.id then
            { item with
              prepareCount := item.prepareCount + 1 }
          else x) ∧
      after.deletions = before.deletions := by

  obtain ⟨target, items,
    htarget, hadvance, hitems, hrecords⟩ :=
    recordedAdvance_execution_shape
      before after deletionId hrun

  cases hfind :
      findMergeItem before.items target with

  | none =>
      simp [advanceDeletion, hfind] at hadvance

  | some item =>
      have hmap :
          items =
            before.items.map (fun x =>
              if x.id == item.id then
                { item with
                  prepareCount :=
                    item.prepareCount + 1 }
              else x) :=
        advanceDeletion_exact_update
          before.items items target item
          hfind hadvance

      exact ⟨target, item, htarget, hfind,
        hitems.trans hmap, hrecords⟩


/--
A successful item lookup returns an item whose insertion
ID matches the requested ID.
-/
theorem findMergeItem_some_id
    (items : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item) :
    item.id = id :=
  deletion_lookup_returns_requested_id items id item hfind


/-!
# Unrelated items survive recorded deletion transitions

Successful retreat and advance both preserve
every allocated item whose ID differs from
the targeted insertion's ID.

This directly connects the executable transition
shapes to our whole-state partition lemmas.

No new axioms or sorry declarations.
-/

theorem recordedRetreat_preserves_other_items
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after) :
    ∃ target,
      recordedDeletionTarget before deletionId =
        some target ∧
      (∀ item, item ∈ after.items →
        item.id ≠ target →
        item ∈ before.items) := by

  obtain ⟨target, original,
    htarget, hfind, hmap, _⟩ :=
    recordedRetreat_exact_map
      before after deletionId hrun

  have hid : original.id = target :=
    findMergeItem_some_id
      before.items target original hfind

  refine ⟨target, htarget, ?_⟩

  intro item hmem hother

  exact mapReplacement_preserves_other_items
    before.items after.items target
    { original with
      prepareCount := original.prepareCount - 1 }
    (by simpa using hid)
    (by simpa [hid] using hmap)
    item hmem hother

theorem recordedAdvance_preserves_other_items
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after) :
    ∃ target,
      recordedDeletionTarget before deletionId =
        some target ∧
      (∀ item, item ∈ after.items →
        item.id ≠ target →
        item ∈ before.items) := by

  obtain ⟨target, original,
    htarget, hfind, hmap, _⟩ :=
    recordedAdvance_exact_map
      before after deletionId hrun

  have hid : original.id = target :=
    findMergeItem_some_id
      before.items target original hfind

  refine ⟨target, htarget, ?_⟩

  intro item hmem hother

  exact mapReplacement_preserves_other_items
    before.items after.items target
    { original with
      prepareCount := original.prepareCount + 1 }
    (by simpa using hid)
    (by simpa [hid] using hmap)
    item hmem hother


/-!
# Executable guard for recorded deletion retreat

A successful recorded deletion retreat identifies an
allocated insertion whose prepare count is at least two.

No new axioms or sorry declarations.
-/

theorem recordedRetreat_target_guard
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after) :
    ∃ target item,
      recordedDeletionTarget before deletionId =
        some target ∧
      findMergeItem before.items target = some item ∧
      item.id = target ∧
      item ∈ before.items ∧
      item.prepareCount >= 2 := by

  obtain ⟨target, items,
    htarget, hretreat, _, _⟩ :=
    recordedRetreat_execution_shape
      before after deletionId hrun

  cases hfind :
      findMergeItem before.items target with

  | none =>
      simp [retreatDeletion, hfind] at hretreat

  | some item =>
      have hid : item.id = target :=
        findMergeItem_some_id
          before.items target item hfind

      have hmem : item ∈ before.items :=
        findMergeItem_returns_member
          before.items target item hfind

      have hcount : item.prepareCount >= 2 :=
        retreatDeletion_requires_two_contributions
          before.items items target item
          hfind hretreat

      exact ⟨target, item,
        htarget, hfind, hid, hmem, hcount⟩


/-!
# Executable guard for recorded deletion advance

A successful recorded deletion advance identifies an
allocated insertion whose prepare count is positive.

No new axioms or sorry declarations.
-/

theorem recordedAdvance_target_guard
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after) :
    ∃ target item,
      recordedDeletionTarget before deletionId =
        some target ∧
      findMergeItem before.items target = some item ∧
      item.id = target ∧
      item ∈ before.items ∧
      item.prepareCount > 0 := by

  obtain ⟨target, items,
    htarget, hadvance, _, _⟩ :=
    recordedAdvance_execution_shape
      before after deletionId hrun

  cases hfind :
      findMergeItem before.items target with

  | none =>
      simp [advanceDeletion, hfind] at hadvance

  | some item =>
      have hid : item.id = target :=
        findMergeItem_some_id
          before.items target item hfind

      have hmem : item ∈ before.items :=
        findMergeItem_returns_member
          before.items target item hfind

      have hcount : item.prepareCount > 0 :=
        advanceDeletion_requires_positive_count
          before.items items target item
          hfind hadvance

      exact ⟨target, item,
        htarget, hfind, hid, hmem, hcount⟩


/-!
# Actual numerical update of a recorded deletion

For retreat, the old counter equals the new counter
plus one.

For advance, the new counter equals the old counter
plus one.

The deletion-record list stays unchanged.

No new axioms or sorry declarations.
-/

theorem recordedRetreat_count_update
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      retreatRecordedDeletion before deletionId =
        some after) :
    ∃ target original,
      recordedDeletionTarget before deletionId =
        some target ∧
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

  obtain ⟨target, original,
    htarget, hfind, hmap, hrecords⟩ :=
    recordedRetreat_exact_map
      before after deletionId hrun

  have hid : original.id = target :=
    findMergeItem_some_id
      before.items target original hfind

  obtain ⟨resolved, updated,
    hres, hretreat, _, _⟩ :=
    recordedRetreat_execution_shape
      before after deletionId hrun

  rw [htarget] at hres
  cases hres

  have hcount : original.prepareCount >= 2 :=
    retreatDeletion_requires_two_contributions
      before.items updated target original
      hfind hretreat

  have hmapTarget :
      after.items =
        before.items.map (fun item =>
          if item.id == target then
            { original with
              prepareCount := original.prepareCount - 1 }
          else item) := by
    simpa [hid] using hmap

  exact ⟨target, original,
    htarget, hid,
    findMergeItem_returns_member
      before.items target original hfind,
    hcount, hmapTarget, hrecords⟩

theorem recordedAdvance_count_update
    (before after : MergeState)
    (deletionId : EventId)
    (hrun :
      advanceRecordedDeletion before deletionId =
        some after) :
    ∃ target original,
      recordedDeletionTarget before deletionId =
        some target ∧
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

  obtain ⟨target, original,
    htarget, hfind, hmap, hrecords⟩ :=
    recordedAdvance_exact_map
      before after deletionId hrun

  have hid : original.id = target :=
    findMergeItem_some_id
      before.items target original hfind

  obtain ⟨resolved, updated,
    hres, hadvance, _, _⟩ :=
    recordedAdvance_execution_shape
      before after deletionId hrun

  rw [htarget] at hres
  cases hres

  have hcount : original.prepareCount > 0 :=
    advanceDeletion_requires_positive_count
      before.items updated target original
      hfind hadvance

  have hmapTarget :
      after.items =
        before.items.map (fun item =>
          if item.id == target then
            { original with
              prepareCount := original.prepareCount + 1 }
          else item) := by
    simpa [hid] using hmap

  exact ⟨target, original,
    htarget, hid,
    findMergeItem_returns_member
      before.items target original hfind,
    hcount, hmapTarget, hrecords⟩

end EgWalker
