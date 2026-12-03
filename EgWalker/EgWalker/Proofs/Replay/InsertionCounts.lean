import EgWalker.Proofs.Replay.ReplayFreshness

/-!
# Count stability under insertion

A new insertion does not modify the deletion-record
table. Since expectedPrepareCount depends on an item's
identity, the version, and the deletion-record table,
its expected value at a fixed version is unchanged.

We also combine this property with the provenance-based
freshness invariant for actual scheduled insertions.

The remaining work is to relate the old parent version
to the new version containing the inserted event.

No new axioms or sorry.
-/

namespace EgWalker

-- ============================================================
-- ICS1. Expected counts depend on deletion records
-- ============================================================

/--
Two states with the same deletion records assign the
same expected prepare count to every specified item
at a fixed version.
-/
theorem expectedPrepareCount_same_deletions
    (before after : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hrecords :
      after.deletions = before.deletions) :
    expectedPrepareCount after version item =
      expectedPrepareCount before version item := by
  unfold expectedPrepareCount
  rw [hrecords]

-- ============================================================
-- ICS2. Actual insertion preserves expected counts
-- ============================================================

/--
After a successful executable insertion, the expected
count of any specified item at the old version remains
unchanged.

This theorem concerns expected counts. Actual counts
of allocated items will be connected in a later lemma.
-/
theorem insertion_preserves_expected_at_fixed_version
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (version : List EventId)
    (item : MergeItem)
    (happly :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    expectedPrepareCount after version item =
      expectedPrepareCount before version item := by
  have hrecords :
      after.deletions = before.deletions :=
    applyNewEvent_insertion_preserves_records
      before after id parents index value happly
  exact expectedPrepareCount_same_deletions
    before after version item hrecords

-- ============================================================
-- ICS3. The scheduled insertion cannot reuse a deletion ID
-- ============================================================

/--
For an actual scheduled insertion:
* the prepared state has no recorded deletion with its ID;
* applying the insertion preserves all deletion records;
* the resulting state still has no such recorded deletion.

This excludes the deletion-ID collision that appeared in
our earlier counterexample.
-/
theorem scheduledInsertion_no_deletion_id_collision
    (graph schedule before after : EventGraph)
    (next : Event)
    (ctx : ReplayContext)
    (prepared merged : MergeState)
    (index : Nat)
    (value : Char)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ next :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hop : next.op = .insert index value)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared)
    (happly :
      applyNewEvent prepared next = some merged) :
    ∀ record,
      record ∈ merged.deletions →
      record.deletionId ≠ next.id := by
  have hfresh :
      ∀ record,
        record ∈ prepared.deletions →
        record.deletionId ≠ next.id :=
    scheduledPrepared_no_future_deletion_id
      graph schedule before after next ctx prepared
      hschedule hsplit hrun hprepare

  cases next with
  | mk id parents op =>
      cases op with
      | insert i ch =>
          have hrecords :
              merged.deletions = prepared.deletions :=
            applyNewEvent_insertion_preserves_records
              prepared merged id parents i ch happly
          intro record hrecord
          apply hfresh record
          rw [← hrecords]
          exact hrecord
      | delete i =>
          simp at hop


/-!
## Expected counts when an insertion ID joins a version

Adding a fresh event ID cannot change existing items'
expected counts when that ID is neither an existing
item's ID nor an existing deletion-record ID.

No sorry declarations or new axioms.
-/

/--
Adding a fresh event ID does not change which recorded
deletions contribute to an existing insertion's count.
-/
theorem insertion_deletion_filter_stable
    (records : List RecordedDeletion)
    (version : List EventId)
    (newId targetId : EventId)
    (hfresh :
      ∀ record, record ∈ records →
        record.deletionId ≠ newId) :
    records.filter (fun record =>
      (newId :: version).contains record.deletionId &&
        (record.targetId == targetId)) =
    records.filter (fun record =>
      version.contains record.deletionId &&
        (record.targetId == targetId)) := by
  induction records with
  | nil =>
      rfl
  | cons record rest ih =>
      have hhead : record.deletionId ≠ newId :=
        hfresh record (List.mem_cons.mpr (Or.inl rfl))
      have htail :
          ∀ r, r ∈ rest → r.deletionId ≠ newId := by
        intro r hr
        exact hfresh r (List.mem_cons.mpr (Or.inr hr))
      simp only [List.filter_cons]
      rw [insertion_contains_cons_of_ne
        version newId record.deletionId hhead]
      rw [ih htail]

/--
If the new ID is different from an existing item's ID
and every recorded deletion ID, that item's expected
prepare count is unchanged by extending the version.
-/
theorem insertion_existing_expected_stable
    (state : MergeState)
    (version : List EventId)
    (newId : EventId)
    (item : MergeItem)
    (hitem : item.id ≠ newId)
    (hfresh :
      ∀ record, record ∈ state.deletions →
        record.deletionId ≠ newId) :
    expectedPrepareCount state
      (newId :: version) item =
    expectedPrepareCount state version item := by
  unfold expectedPrepareCount
  rw [insertion_contains_cons_of_ne
    version newId item.id hitem]
  rw [insertion_deletion_filter_stable
    state.deletions version newId item.id hfresh]


/-!
## The new insertion's expected prepare count

An insertion initially receives prepareCount = 1.
That value is consistent with expectedPrepareCount
provided no older deletion record targets its ID.

We also prove preservation of existing expected counts
across an actual successful insertion operation.

The remaining proof obligations are:
* establishing target freshness in reachable states,
* proving the executable insertion record's shape,
* carrying actual counts across the changed item list.

No new axioms or sorry.
-/

/--
A list containing no deletion targeting an ID contributes
zero such deletions to any version.
-/
theorem insertion_no_target_filter
    (records : List RecordedDeletion)
    (version : List EventId)
    (id : EventId)
    (hno :
      ∀ record, record ∈ records →
        record.targetId ≠ id) :
    records.filter (fun record =>
      version.contains record.deletionId &&
        (record.targetId == id)) = [] := by
  induction records with
  | nil =>
      rfl
  | cons record rest ih =>
      have hneq : record.targetId ≠ id :=
        hno record (List.mem_cons.mpr (Or.inl rfl))
      have hfalse :
          (record.targetId == id) = false := by
        cases h : record.targetId == id with
        | false =>
            rfl
        | true =>
            have heq :=
              eventId_beq_implies_eq
                record.targetId id h
            exact False.elim (hneq heq)
      have htail :
          ∀ r, r ∈ rest → r.targetId ≠ id := by
        intro r hr
        exact hno r (List.mem_cons.mpr (Or.inr hr))
      simp only [List.filter_cons]
      simp [hfalse, ih htail]

/--
A newly introduced insertion with no preexisting
deletion targeting it has expected count exactly one.
-/
theorem insertion_new_expected_one
    (state : MergeState)
    (version : List EventId)
    (id : EventId)
    (item : MergeItem)
    (hid : item.id = id)
    (hno :
      ∀ record, record ∈ state.deletions →
        record.targetId ≠ id) :
    expectedPrepareCount state
      (id :: version) item = 1 := by
  have hself : (id == id) = true := by
    cases id with
    | mk replica seq =>
        change (replica == replica && seq == seq) = true
        simp
  have hpresent :
      (id :: version).contains item.id = true := by
    apply (insertion_contains_iff_mem
      (id :: version) item.id).mpr
    exact List.mem_cons.mpr (Or.inl hid)
  have hfilter :=
    insertion_no_target_filter
      state.deletions (id :: version) id hno
  unfold expectedPrepareCount
  rw [hpresent]
  rw [show
    (state.deletions.filter (fun record =>
      (id :: version).contains record.deletionId &&
        (record.targetId == item.id))) = [] by
          simpa [hid] using hfilter]
  rfl

/--
The executable insertion preserves the old items'
expected counts after extending the causal version,
assuming the new event ID is fresh in deletion records.
-/
theorem actual_insertion_existing_expected
    (before after : MergeState)
    (version : List EventId)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (item : MergeItem)
    (happly :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after)
    (hitem : item.id ≠ id)
    (hfresh :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ id) :
    expectedPrepareCount after
      (id :: version) item =
    expectedPrepareCount before version item := by
  have hrecords :
      after.deletions = before.deletions :=
    applyNewEvent_insertion_preserves_records
      before after id parents index value happly
  calc
    expectedPrepareCount after (id :: version) item =
        expectedPrepareCount before (id :: version) item :=
      expectedPrepareCount_same_deletions
        before after (id :: version) item hrecords
    _ = expectedPrepareCount before version item :=
      insertion_existing_expected_stable
        before version id item hitem hfresh

/--
After an actual successful insertion, any record with
the new ID and initial count one agrees with the
extended-version count specification, provided no
old deletion record targeted that ID.
-/
theorem actual_insertion_new_count
    (before after : MergeState)
    (version : List EventId)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (item : MergeItem)
    (happly :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after)
    (hid : item.id = id)
    (hcount : item.prepareCount = 1)
    (hno :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ id) :
    item.prepareCount =
      expectedPrepareCount after (id :: version) item := by
  have hrecords :
      after.deletions = before.deletions :=
    applyNewEvent_insertion_preserves_records
      before after id parents index value happly
  have hnoAfter :
      ∀ record, record ∈ after.deletions →
        record.targetId ≠ id := by
    intro record hr
    apply hno record
    rw [← hrecords]
    exact hr
  rw [hcount]
  exact (insertion_new_expected_one
    after version id item hid hnoAfter).symm

end EgWalker
