import EgWalker.CausalTransitions

/-!
# VersionsAndCounts

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section Z: Exact retreat and advance membership
-- ============================================================

/--
An event is selected for retreat exactly when it has
already been applied, belongs to the old prepare version,
and does not belong to the new prepare version.
-/
theorem eventsToRetreat_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    event ∈ eventsToRetreat applied oldVersion newVersion ↔
      event ∈ applied ∧
      (oldVersion.contains event.id &&
        !(newVersion.contains event.id)) = true := by
  simp [eventsToRetreat]

/--
An event is selected for advance exactly when it has
already been applied, belongs to the new prepare version,
and does not belong to the old prepare version.
-/
theorem eventsToAdvance_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    event ∈ eventsToAdvance applied oldVersion newVersion ↔
      event ∈ applied ∧
      (newVersion.contains event.id &&
        !(oldVersion.contains event.id)) = true := by
  simp [eventsToAdvance]


-- ============================================================
-- Section AA: Retreat and advance are disjoint
-- ============================================================

/--
An event cannot be selected for both retreat and advance
during the same prepare-version transition.
-/
theorem retreat_advance_disjoint
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hretreat :
      event ∈ eventsToRetreat applied oldVersion newVersion)
    (hadvance :
      event ∈ eventsToAdvance applied oldVersion newVersion) :
    False := by
  have hr :=
    (eventsToRetreat_membership
      applied oldVersion newVersion event).mp hretreat
  have ha :=
    (eventsToAdvance_membership
      applied oldVersion newVersion event).mp hadvance
  cases hOld : oldVersion.contains event.id <;>
    cases hNew : newVersion.contains event.id <;>
    simp [hOld, hNew] at hr ha


-- ============================================================
-- Section AB: Schedule respects target-version membership
-- ============================================================

/--
Every event chosen for retreat is absent from the
target prepare version.
-/
theorem retreated_event_absent_from_target
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hretreat :
      event ∈ eventsToRetreat applied oldVersion newVersion) :
    newVersion.contains event.id = false := by
  have hr :=
    (eventsToRetreat_membership
      applied oldVersion newVersion event).mp hretreat
  cases hNew : newVersion.contains event.id with
  | false =>
      rfl
  | true =>
      simp [hNew] at hr

/--
Every event chosen for advance belongs to the
target prepare version.
-/
theorem advanced_event_in_target
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hadvance :
      event ∈ eventsToAdvance applied oldVersion newVersion) :
    newVersion.contains event.id = true := by
  have ha :=
    (eventsToAdvance_membership
      applied oldVersion newVersion event).mp hadvance
  cases hNew : newVersion.contains event.id with
  | false =>
      simp [hNew] at ha
  | true =>
      rfl


-- ============================================================
-- Section AC: Target-version membership reconstruction
-- ============================================================

/--
For an already-applied event, membership in the new
prepare version is determined by:

1. Whether the event was in the old version and
   was not selected for retreat, or
2. Whether it was selected for advance.

This proves that the retreat/advance schedule makes
the correct membership decisions.
-/
theorem target_membership_after_schedule
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hApplied : event ∈ applied) :
    newVersion.contains event.id = true ↔
      ((oldVersion.contains event.id = true ∧
        event ∉ eventsToRetreat
          applied oldVersion newVersion) ∨
       event ∈ eventsToAdvance
          applied oldVersion newVersion) := by
  cases hOld : oldVersion.contains event.id <;>
    cases hNew : newVersion.contains event.id <;>
      simp [eventsToRetreat_membership,
        eventsToAdvance_membership,
        hApplied, hOld, hNew]


-- ============================================================
-- Section AD: Prepare-state reconstruction invariant
-- ============================================================

/--
The expected prepare count for a character in a causal
version.

An insertion outside the version contributes zero.

An insertion inside the version contributes one, plus
one for every recorded deletion in that version that
targets the insertion.
-/
def expectedPrepareCount
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem) : Nat :=
  if version.contains item.id then
    1 + (state.deletions.filter (fun deletion =>
      version.contains deletion.deletionId &&
      (deletion.targetId == item.id))).length
  else
    0

/--
The prepare state correctly represents a causal version
when every allocated character has its expected count.
-/
def PrepareStateMatchesVersion
    (state : MergeState)
    (version : List EventId) : Prop :=
  ∀ item, item ∈ state.items →
    item.prepareCount =
      expectedPrepareCount state version item

/--
The initially empty merge state correctly represents
the empty causal version.
-/
theorem empty_prepare_state_matches_version :
    PrepareStateMatchesVersion emptyMergeState [] := by
  intro item hmem
  simp [emptyMergeState] at hmem

/--
If the prepare state matches a version and an insertion
is absent from that version, its prepare count is zero.
-/
theorem absent_insertion_has_zero_prepare_count
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (habsent : version.contains item.id = false) :
    item.prepareCount = 0 := by
  have hcount := hmatch item hmem
  simpa [expectedPrepareCount, habsent] using hcount

/--
If an insertion belongs to the prepare version, its
count includes one contribution from the insertion
and one from each causally included deletion.
-/
theorem present_insertion_has_expected_prepare_count
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hpresent : version.contains item.id = true) :
    item.prepareCount =
      1 + (state.deletions.filter (fun deletion =>
        version.contains deletion.deletionId &&
        (deletion.targetId == item.id))).length := by
  have hcount := hmatch item hmem
  simpa [expectedPrepareCount, hpresent] using hcount


-- ============================================================
-- Section AE: Deletion-record stability
-- ============================================================

/--
Retreating a recorded deletion changes its target's
prepare count, but does not remove the deletion record.
-/
theorem retreatRecordedDeletion_preserves_records
    (state after : MergeState)
    (id : EventId)
    (hretreat :
      retreatRecordedDeletion state id = some after) :
    after.deletions = state.deletions := by
  unfold retreatRecordedDeletion at hretreat
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [htarget] at hretreat
  | some target =>
      cases hitems : retreatDeletion state.items target with
      | none =>
          simp [htarget, hitems] at hretreat
      | some items =>
          simp [htarget, hitems] at hretreat
          cases hretreat
          rfl

/--
Advancing a recorded deletion restores its contribution
to prepare state without adding a new deletion record.
-/
theorem advanceRecordedDeletion_preserves_records
    (state after : MergeState)
    (id : EventId)
    (hadvance :
      advanceRecordedDeletion state id = some after) :
    after.deletions = state.deletions := by
  unfold advanceRecordedDeletion at hadvance
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [htarget] at hadvance
  | some target =>
      cases hitems : advanceDeletion state.items target with
      | none =>
          simp [htarget, hitems] at hadvance
      | some items =>
          simp [htarget, hitems] at hadvance
          cases hadvance
          rfl

/--
Retreating any previously applied event preserves
the complete deletion-record table.
-/
theorem retreatAppliedEvent_preserves_records
    (state after : MergeState)
    (event : Event)
    (hretreat :
      retreatAppliedEvent state event = some after) :
    after.deletions = state.deletions := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases hitems : retreatInsertion state.items eid with
          | none =>
              simp [retreatAppliedEvent, hitems] at hretreat
          | some items =>
              simp [retreatAppliedEvent, hitems] at hretreat
              cases hretreat
              rfl
      | delete index =>
          apply retreatRecordedDeletion_preserves_records
            state after eid
          simpa [retreatAppliedEvent] using hretreat

/--
Advancing any previously applied event preserves
the complete deletion-record table.
-/
theorem advanceAppliedEvent_preserves_records
    (state after : MergeState)
    (event : Event)
    (hadvance :
      advanceAppliedEvent state event = some after) :
    after.deletions = state.deletions := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases hitems : advanceInsertion state.items eid with
          | none =>
              simp [advanceAppliedEvent, hitems] at hadvance
          | some items =>
              simp [advanceAppliedEvent, hitems] at hadvance
              cases hadvance
              rfl
      | delete index =>
          apply advanceRecordedDeletion_preserves_records
            state after eid
          simpa [advanceAppliedEvent] using hadvance

/--
For a fixed causal version and insertion record, the
expected prepare count depends on recorded deletions,
not on the state's current prepare counts.
-/
theorem expectedPrepareCount_same_records
    (before after : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hrecords :
      before.deletions = after.deletions) :
    expectedPrepareCount before version item =
      expectedPrepareCount after version item := by
  simp [expectedPrepareCount, hrecords]


-- ============================================================
-- Section AF: Exact prepare-count updates
-- ============================================================

/--
A successful replacement produces exactly the list obtained
by replacing records whose IDs match the new record's ID.

All other records remain unchanged.
-/
theorem replaceMergeItem_success_shape
    (items after : MergeItems)
    (newItem : MergeItem)
    (hreplace :
      replaceMergeItem items newItem = some after) :
    after =
      items.map (fun x =>
        if x.id == newItem.id then newItem else x) := by
  unfold replaceMergeItem at hreplace
  split at hreplace
  · cases hreplace
    rfl
  · simp at hreplace


/--
Successfully retreating an insertion sets its prepare count
to zero, preserving all other records.
-/
theorem retreatInsertion_exact_update
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hretreat :
      retreatInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 0 }
        else x) := by
  simp [retreatInsertion, hfind] at hretreat
  exact replaceMergeItem_success_shape
    items after
    { item with prepareCount := 0 }
    hretreat.2


/--
Successfully advancing an insertion sets its prepare count
to one, preserving all other records.
-/
theorem advanceInsertion_exact_update
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hadvance :
      advanceInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 1 }
        else x) := by
  simp [advanceInsertion, hfind] at hadvance
  exact replaceMergeItem_success_shape
    items after
    { item with prepareCount := 1 }
    hadvance.2


/--
Successfully retreating a deletion decrements the prepare
count of its target by one, preserving all other records.
-/
theorem retreatDeletion_exact_update
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items target = some item)
    (hretreat :
      retreatDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount - 1 }
        else x) := by
  simp [retreatDeletion, hfind] at hretreat
  exact replaceMergeItem_success_shape
    items after
    { item with
      prepareCount := item.prepareCount - 1 }
    hretreat.2


/--
Successfully advancing a deletion increments the prepare
count of its target by one, preserving all other records.
-/
theorem advanceDeletion_exact_update
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items target = some item)
    (hadvance :
      advanceDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount + 1 }
        else x) := by
  simp [advanceDeletion, hfind] at hadvance
  exact replaceMergeItem_success_shape
    items after
    { item with
      prepareCount := item.prepareCount + 1 }
    hadvance.2


-- ============================================================
-- Section AG: Causal-version equivalence
-- ============================================================

/--
Two causal versions are equivalent when they contain
exactly the same event IDs.

Their list order and duplicate occurrences are irrelevant
to this definition.
-/
def SameVersionMembers
    (v1 v2 : List EventId) : Prop :=
  ∀ id : EventId,
    v1.contains id = v2.contains id

/--
Equivalent causal versions give the same expected
prepare count for every insertion record.
-/
theorem expectedPrepareCount_same_version
    (state : MergeState)
    (v1 v2 : List EventId)
    (item : MergeItem)
    (hsame : SameVersionMembers v1 v2) :
    expectedPrepareCount state v1 item =
      expectedPrepareCount state v2 item := by
  unfold SameVersionMembers at hsame
  simp [expectedPrepareCount, hsame]

/--
If a merge state correctly represents one version,
it also correctly represents any equivalent version.
-/
theorem prepareStateMatches_equivalent_version
    (state : MergeState)
    (v1 v2 : List EventId)
    (hsame : SameVersionMembers v1 v2)
    (hmatch : PrepareStateMatchesVersion state v1) :
    PrepareStateMatchesVersion state v2 := by
  intro item hmem
  calc
    item.prepareCount =
        expectedPrepareCount state v1 item :=
      hmatch item hmem
    _ = expectedPrepareCount state v2 item :=
      expectedPrepareCount_same_version
        state v1 v2 item hsame

/--
Causal-version equivalence is symmetric.
-/
theorem sameVersionMembers_symm
    (v1 v2 : List EventId)
    (hsame : SameVersionMembers v1 v2) :
    SameVersionMembers v2 v1 := by
  intro id
  exact (hsame id).symm

/--
Causal-version equivalence is transitive.
-/
theorem sameVersionMembers_trans
    (v1 v2 v3 : List EventId)
    (h12 : SameVersionMembers v1 v2)
    (h23 : SameVersionMembers v2 v3) :
    SameVersionMembers v1 v3 := by
  intro id
  calc
    v1.contains id = v2.contains id := h12 id
    _ = v3.contains id := h23 id

end EgWalker
