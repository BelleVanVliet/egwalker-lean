import EgWalker.Proofs.Replay.CausalSchedules
import EgWalker.Proofs.Replay.CountPreconditions
import EgWalker.Proofs.Replay.PrepareReconstruction

/-!
# CountTransitionLaws

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Count checks for insertion retreat

Successful insertion retreat requires the existing
insertion record to have prepare count exactly one.

No axioms or sorry declarations.
-/

theorem retreatInsertion_requires_count_one
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hrun : retreatInsertion items id = some after) :
    item.prepareCount = 1 := by
  simp [retreatInsertion, hfind] at hrun
  exact hrun.1

theorem retreatInsertion_sets_count_zero
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hrun : retreatInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 0 }
        else x) :=
  retreatInsertion_exact_update items after id item hfind hrun


/-!
# Count checks for insertion advance

Successful insertion advance requires the item to
be absent from the current prepare version at the
level of its actual prepare count.

No axioms or sorry declarations.
-/

theorem advanceInsertion_requires_count_zero
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hrun : advanceInsertion items id = some after) :
    item.prepareCount = 0 := by
  simp [advanceInsertion, hfind] at hrun
  exact hrun.1

theorem advanceInsertion_sets_count_one
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hrun : advanceInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 1 }
        else x) :=
  advanceInsertion_exact_update items after id item hfind hrun


/-!
# Count checks for deletion retreat and advance

Deletion retreat decrements a target's count.
Deletion advance increments a target's count.

Both operations enforce their numeric preconditions,
but do not independently verify causal-version
membership. That is a scheduler obligation.

No axioms or sorry declarations.
-/

theorem retreatDeletion_requires_two_contributions
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind :
      findMergeItem items target = some item)
    (hrun :
      retreatDeletion items target = some after) :
    item.prepareCount >= 2 := by
  simp [retreatDeletion, hfind] at hrun
  exact hrun.1

theorem advanceDeletion_requires_positive_count
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind :
      findMergeItem items target = some item)
    (hrun :
      advanceDeletion items target = some after) :
    item.prepareCount > 0 := by
  simp [advanceDeletion, hfind] at hrun
  exact hrun.1

theorem retreatDeletion_updates_target_count
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind :
      findMergeItem items target = some item)
    (hrun :
      retreatDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount - 1 }
        else x) :=
  retreatDeletion_exact_update items after target item hfind hrun

theorem advanceDeletion_updates_target_count
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind :
      findMergeItem items target = some item)
    (hrun :
      advanceDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount + 1 }
        else x) :=
  advanceDeletion_exact_update items after target item hfind hrun


/-!
# Membership requirements of scheduled transitions

The scheduler selects an event for retreat only
when it is in the old version and absent from the
new version.

The reverse is true for advancement.

These results apply to actual scheduled events,
not arbitrary retreat/advance calls.

No axioms or sorry declarations.
-/

theorem scheduledRetreat_count_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hselected :
      event ∈ eventsToRetreat
        applied oldVersion newVersion) :
    oldVersion.contains event.id = true ∧
    newVersion.contains event.id = false := by
  have hmem :
      event ∈ applied := by
    unfold eventsToRetreat at hselected
    have hfiltered :
        event ∈ applied.filter
          (fun e =>
            oldVersion.contains e.id &&
            !(newVersion.contains e.id)) := by
      simpa using hselected
    exact (List.mem_filter.mp hfiltered).1

  exact
    (retreat_schedule_exact_membership
      applied oldVersion newVersion
      event hmem).mp hselected

theorem scheduledAdvance_count_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hselected :
      event ∈ eventsToAdvance
        applied oldVersion newVersion) :
    oldVersion.contains event.id = false ∧
    newVersion.contains event.id = true := by
  have hmem :
      event ∈ applied := by
    unfold eventsToAdvance at hselected
    exact (List.mem_filter.mp hselected).1

  exact
    (advance_schedule_exact_membership
      applied oldVersion newVersion
      event hmem).mp hselected


/-!
# Connect count invariants with transition guards

Prepare-state count correctness determines which
insertion operations can be active in a version.

An allocated insertion absent from a version has
prepare count zero.

An allocated insertion present in a version has
strictly positive prepare count.

Together with the executable guards, these facts
identify the valid insertion retreat/advance cases.

No axioms or sorry declarations.
-/

theorem matched_insertion_absent_has_zero_count
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hitem : item ∈ state.items)
    (habsent :
      version.contains item.id = false) :
    item.prepareCount = 0 :=
  absent_insertion_has_zero_prepare_count state version item hmatch hitem habsent

theorem matched_insertion_present_has_positive_count
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hitem : item ∈ state.items)
    (hpresent :
      version.contains item.id = true) :
    0 < item.prepareCount :=
  matched_present_insertion_positive state version item hmatch hitem hpresent

/--
A successful insertion retreat cannot target an item
absent from the represented version, assuming the
starting count invariant holds.
-/
theorem retreatInsertion_requires_version_membership
    (state : MergeState)
    (version : List EventId)
    (after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hfind :
      findMergeItem state.items id = some item)
    (hmem : item ∈ state.items)
    (hrun :
      retreatInsertion state.items id = some after) :
    version.contains item.id = true := by

  cases hpresent : version.contains item.id with

  | true =>
      rfl

  | false =>
      have hzero :
          item.prepareCount = 0 :=
        matched_insertion_absent_has_zero_count
          state version item hmatch hmem hpresent

      have hone :
          item.prepareCount = 1 :=
        retreatInsertion_requires_count_one
          state.items after id item hfind hrun

      omega

/--
A successful insertion advance cannot target an item
already present in the represented version, assuming
the starting count invariant holds.
-/
theorem advanceInsertion_requires_version_absence
    (state : MergeState)
    (version : List EventId)
    (after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hfind :
      findMergeItem state.items id = some item)
    (hmem : item ∈ state.items)
    (hrun :
      advanceInsertion state.items id = some after) :
    version.contains item.id = false := by

  cases hpresent : version.contains item.id with

  | false =>
      rfl

  | true =>
      have hpositive :
          0 < item.prepareCount :=
        matched_insertion_present_has_positive_count
          state version item hmatch hmem hpresent

      have hzero :
          item.prepareCount = 0 :=
        advanceInsertion_requires_count_zero
          state.items after id item hfind hrun

      omega


/-!
# Filter stability across causal versions

If two versions agree on membership of every
recorded deletion, they select exactly the same
deletion records for a given insertion target.

No new axioms or sorry declarations.
-/

theorem countFilter_stable
    (records : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (target : EventId) :
    (∀ record, record ∈ records →
      oldVersion.contains record.deletionId =
        newVersion.contains record.deletionId) →
    records.filter (fun record =>
      oldVersion.contains record.deletionId &&
        (record.targetId == target)) =
    records.filter (fun record =>
      newVersion.contains record.deletionId &&
        (record.targetId == target)) := by

  induction records with
  | nil =>
      intro _
      rfl

  | cons record rest ih =>
      intro hstable

      have hhead :
          oldVersion.contains record.deletionId =
            newVersion.contains record.deletionId :=
        hstable record (List.mem_cons.mpr (Or.inl rfl))

      have htail :
          ∀ r, r ∈ rest →
            oldVersion.contains r.deletionId =
              newVersion.contains r.deletionId := by
        intro r hr
        exact hstable r
          (List.mem_cons.mpr (Or.inr hr))

      simp only [List.filter_cons]
      rw [hhead, ih htail]


/-!
# Expected counts are stable under equivalent membership

If two causal versions agree on:
1. whether an insertion is present;
2. membership of each recorded deletion;

then that insertion's expected count is unchanged.

No new axioms or sorry declarations.
-/

theorem expectedCount_stable_under_membership
    (state : MergeState)
    (oldVersion newVersion : List EventId)
    (item : MergeItem)
    (hitem :
      oldVersion.contains item.id =
        newVersion.contains item.id)
    (hdeletions :
      ∀ record, record ∈ state.deletions →
        oldVersion.contains record.deletionId =
          newVersion.contains record.deletionId) :
    expectedPrepareCount state oldVersion item =
      expectedPrepareCount state newVersion item := by

  have hfilters :=
    countFilter_stable
      state.deletions oldVersion newVersion
      item.id hdeletions

  unfold expectedPrepareCount
  rw [hitem, hfilters]

/--
The same equation applies after retreat, provided
the event's removal does not change membership of
this insertion or any recorded deletion.
-/
theorem expectedCount_stable_after_retreat
    (state : MergeState)
    (version : List EventId)
    (event : Event)
    (item : MergeItem)
    (hitem :
      version.contains item.id =
        (retreatVersionStep version event).contains item.id)
    (hdeletions :
      ∀ record, record ∈ state.deletions →
        version.contains record.deletionId =
          (retreatVersionStep version event).contains
            record.deletionId) :
    expectedPrepareCount state version item =
      expectedPrepareCount state
        (retreatVersionStep version event) item := by

  exact expectedCount_stable_under_membership
    state version (retreatVersionStep version event)
    item hitem hdeletions

end EgWalker
