import EgWalker.Proofs.Causal.ReplayWitness
import EgWalker.Proofs.Replay.RecordedDeletionLog

/-!
# DeletionProvenance

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Insertion law: necessary state-validity conditions

A state may satisfy PrepareStateMatchesVersion while
containing a deletion record that references the ID
of a future insertion.

This executable example checks why freshness of
recorded deletion IDs matters to the apply law.

No sorry declarations or new axioms.
-/

private def witnessOldId : EventId :=
  { replica := 1, seq := 1 }

private def witnessNewId : EventId :=
  { replica := 2, seq := 1 }

private def witnessOldEvent : Event :=
  { id := witnessOldId,
    parents := [],
    op := .insert 0 'A' }

private def witnessNewEvent : Event :=
  { id := witnessNewId,
    parents := [witnessOldId],
    op := .insert 0 'B' }

private def witnessGraph : EventGraph :=
  [witnessOldEvent, witnessNewEvent]

private def witnessOldItem : MergeItem :=
  { id := witnessOldId,
    value := 'A',
    prepareCount := 1,
    effectVisible := true }

private def witnessPrepared : MergeState :=
  { items := [witnessOldItem],
    deletions :=
      [{ deletionId := witnessNewId,
         targetId := witnessOldId }] }

private def witnessParentVersion : List EventId :=
  parentVersionIds witnessGraph witnessNewEvent

-- The parent version includes the old insertion,
-- but not the new insertion.
#guard witnessParentVersion.contains witnessOldId
#guard !(witnessParentVersion.contains witnessNewId)

-- The old insertion initially has the expected count.
#guard expectedPrepareCount
  witnessPrepared witnessParentVersion witnessOldItem == 1

-- The executable insertion succeeds despite the
-- conflicting ID in the deletion-record table.
#guard (applyNewEvent
  witnessPrepared witnessNewEvent).isSome

-- Check that the resulting count of the existing item
-- disagrees with its new version-indexed expectation.
private def witnessCountMismatch : Bool :=
  match applyNewEvent witnessPrepared witnessNewEvent with
  | none => false
  | some after =>
      match findMergeItem after.items witnessOldId with
      | none => false
      | some item =>
          item.prepareCount !=
            expectedPrepareCount after
              (witnessNewId :: witnessParentVersion) item

#guard witnessCountMismatch


/-!
# Deletion-record provenance

Every stored deletion record must be backed by an
already-applied deletion event with the same event ID.

This prevents a future insertion ID from appearing in
an existing deletion record, provided the next event
has a fresh ID relative to applied history.

These proofs do not assume the desired provenance
property as an axiom. We prove preservation under
individual transitions, starting from the empty state.
-/

-- ============================================================
-- DP1. Define deletion-record provenance
-- ============================================================

def DeletionRecordProvenance
    (applied : EventGraph) (state : MergeState) : Prop :=
  ∀ record, record ∈ state.deletions →
    ∃ event, event ∈ applied ∧
      event.id = record.deletionId ∧
      ∃ index, event.op = .delete index

-- ============================================================
-- DP2. The initial state satisfies provenance
-- ============================================================

theorem empty_deletion_provenance :
    DeletionRecordProvenance [] emptyMergeState := by
  intro record hrecord
  simp [emptyMergeState] at hrecord

-- ============================================================
-- DP3. Preserving records preserves provenance
-- ============================================================

theorem provenance_same_records
    (applied : EventGraph)
    (before after : MergeState)
    (hprov : DeletionRecordProvenance applied before)
    (hrecords : after.deletions = before.deletions) :
    DeletionRecordProvenance applied after := by
  intro record hrecord
  apply hprov record
  rw [← hrecords]
  exact hrecord

theorem provenance_retreatAppliedEvent
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event)
    (hprov : DeletionRecordProvenance applied before)
    (hretreat :
      retreatAppliedEvent before event = some after) :
    DeletionRecordProvenance applied after := by
  apply provenance_same_records applied before after hprov
  exact retreatAppliedEvent_preserves_records
    before after event hretreat

theorem provenance_advanceAppliedEvent
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event)
    (hprov : DeletionRecordProvenance applied before)
    (hadvance :
      advanceAppliedEvent before event = some after) :
    DeletionRecordProvenance applied after := by
  apply provenance_same_records applied before after hprov
  exact advanceAppliedEvent_preserves_records
    before after event hadvance

-- ============================================================
-- DP4. New insertions preserve provenance
-- ============================================================

theorem provenance_apply_insertion
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hprov : DeletionRecordProvenance applied before)
    (happly :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    DeletionRecordProvenance
      (applied ++
        [{ id := id, parents := parents,
           op := .insert index value }])
      after := by
  intro record hrecord
  have hrecords :
      after.deletions = before.deletions :=
    applyNewEvent_insertion_preserves_records
      before after id parents index value happly
  have hold : record ∈ before.deletions := by
    rw [← hrecords]
    exact hrecord
  obtain ⟨prior, hprior, hid, hdelete⟩ :=
    hprov record hold
  refine ⟨prior, ?_, hid, hdelete⟩
  exact List.mem_append.mpr (Or.inl hprior)

-- ============================================================
-- DP5. Extending history with a new deletion record
-- ============================================================

theorem provenance_extend_deletion
    (applied : EventGraph)
    (before after : MergeState)
    (next : Event)
    (newRecord : RecordedDeletion)
    (index : Nat)
    (hprov : DeletionRecordProvenance applied before)
    (hshape :
      after.deletions = newRecord :: before.deletions)
    (hid : next.id = newRecord.deletionId)
    (hop : next.op = .delete index) :
    DeletionRecordProvenance
      (applied ++ [next]) after := by
  intro record hrecord
  have hcons :
      record ∈ newRecord :: before.deletions := by
    rw [← hshape]
    exact hrecord
  rcases List.mem_cons.mp hcons with heq | hold
  · subst record
    refine ⟨next, ?_, hid, ⟨index, hop⟩⟩
    exact List.mem_append.mpr
      (Or.inr (List.mem_singleton_self next))
  · obtain ⟨prior, hprior, hpriorId, hdelete⟩ :=
      hprov record hold
    refine ⟨prior, ?_, hpriorId, hdelete⟩
    exact List.mem_append.mpr (Or.inl hprior)

-- ============================================================
-- DP6. Provenance excludes future-ID collisions
-- ============================================================

/--
If a new event has an ID distinct from every applied
event, no existing deletion record can have that ID.
-/
theorem provenance_excludes_fresh_id
    (applied : EventGraph)
    (state : MergeState)
    (next : Event)
    (hprov : DeletionRecordProvenance applied state)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id) :
    ∀ record, record ∈ state.deletions →
      record.deletionId ≠ next.id := by
  intro record hrecord
  obtain ⟨prior, hprior, hid, _⟩ :=
    hprov record hrecord
  intro hcollision
  exact hfresh prior hprior
    (hid.trans hcollision)

/--
In particular, no deletion record may claim the
identity of a genuinely fresh insertion event.
-/
theorem provenance_excludes_future_insertion
    (applied : EventGraph)
    (state : MergeState)
    (id : EventId)
    (hprov : DeletionRecordProvenance applied state)
    (hfresh :
      ∀ prior, prior ∈ applied → prior.id ≠ id) :
    ∀ record, record ∈ state.deletions →
      record.deletionId ≠ id := by
  let next : Event :=
    { id := id, parents := [], op := .insert 0 'A' }
  have hnext :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id := by
    intro prior hprior
    exact hfresh prior hprior
  exact provenance_excludes_fresh_id
    applied state next hprov hnext


/-!
# Provenance preservation for actual deletion application

We prove that successful execution of applyNewDeletion
produces a deletion record with the event's own ID.

We then connect this executable behavior to the
DeletionRecordProvenance invariant.

No sorry declarations or new axioms.
-/

-- ============================================================
-- DAP1. Resolving a deletion preserves its event ID
-- ============================================================

theorem resolveDeletion_has_event_id
    (items : MergeItems)
    (id : EventId)
    (index : Nat)
    (record : RecordedDeletion)
    (hresolve :
      resolveDeletion items id index = some record) :
    record.deletionId = id := by
  unfold resolveDeletion at hresolve
  cases htarget : insertionAtPrepareIndex items index with
  | none =>
      simp [htarget] at hresolve
  | some target =>
      simp [htarget] at hresolve
      cases hresolve
      rfl

-- ============================================================
-- DAP2. Actual deletion application creates its record
-- ============================================================

/--
When applyNewDeletion succeeds, its resulting deletion
table is exactly one new record followed by the old table.

The new record carries the deletion event's ID.
-/
theorem applyNewDeletion_record_shape
    (before after : MergeState)
    (id : EventId)
    (index : Nat)
    (happly :
      applyNewDeletion before id index = some after) :
    ∃ record : RecordedDeletion,
      after.deletions = record :: before.deletions ∧
      record.deletionId = id := by
  unfold applyNewDeletion at happly

  by_cases hrecord :
      (recordedDeletionTarget before id).isSome = true
  · simp [hrecord] at happly
  · simp [hrecord] at happly

    cases hresolve :
        resolveDeletion before.items id index with
    | none =>
        simp [hresolve] at happly
    | some record =>
        simp [hresolve] at happly

        have hid : record.deletionId = id :=
          resolveDeletion_has_event_id
            before.items id index record hresolve

        cases hfind :
            findMergeItem before.items record.targetId with
        | none =>
            simp [hfind] at happly
        | some item =>
            simp [hfind] at happly

            by_cases hcount : item.prepareCount = 1
            · cases hreplace :
                  replaceMergeItem before.items
                    { item with
                      prepareCount := item.prepareCount + 1,
                      effectVisible := false } with
              | none =>
                  simp [hcount] at hreplace
                  simp [hcount, hreplace] at happly
              | some items =>
                  simp [hcount] at hreplace
                  simp [hcount, hreplace] at happly
                  cases happly
                  exact ⟨record, rfl, hid⟩
            · simp [hcount] at happly

-- ============================================================
-- DAP3. Successful deletions preserve provenance
-- ============================================================

/--
A successfully applied deletion preserves provenance,
provided the prior state already satisfied provenance.

This theorem uses the actual executable deletion handler,
rather than assuming a record-append shape.
-/
theorem provenance_apply_deletion
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      DeletionRecordProvenance applied before)
    (happly :
      applyNewEvent before
        { id := id, parents := parents,
          op := .delete index } = some after) :
    DeletionRecordProvenance
      (applied ++
        [{ id := id, parents := parents,
           op := .delete index }])
      after := by
  have hdelete :
      applyNewDeletion before id index = some after := by
    simpa [applyNewEvent] using happly

  obtain ⟨record, hshape, hid⟩ :=
    applyNewDeletion_record_shape
      before after id index hdelete

  exact provenance_extend_deletion
    applied before after
    { id := id, parents := parents,
      op := .delete index }
    record index hprov hshape
    (by simpa using hid.symm)
    rfl


/-!
# Deletion provenance throughout executable replay

The provenance invariant states that each recorded deletion
corresponds to a deletion event in the applied history.

We prove preservation through:
1. sequences of retreat operations,
2. sequences of advance operations,
3. prepareForEvent,
4. applyNewEvent,
5. replayOneEvent,
6. arbitrary successful replay prefixes.

No new axioms or sorry declarations.
-/

-- ============================================================
-- RDP1. Retreat and advance sequences preserve provenance
-- ============================================================

theorem provenance_retreat_fold
    (applied events : EventGraph)
    (before after : MergeState)
    (hprov : DeletionRecordProvenance applied before)
    (hrun :
      events.foldlM
        (fun state event => retreatAppliedEvent state event)
        before = some after) :
    DeletionRecordProvenance applied after := by
  induction events generalizing before with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hprov
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : retreatAppliedEvent before event with
      | none =>
          simp [hstep] at hrun
      | some intermediate =>
          have hrest :
              rest.foldlM
                (fun state event =>
                  retreatAppliedEvent state event)
                intermediate = some after := by
            simpa [hstep] using hrun
          have hmiddle :=
            provenance_retreatAppliedEvent
              applied before intermediate event hprov hstep
          exact ih intermediate hmiddle hrest

theorem provenance_advance_fold
    (applied events : EventGraph)
    (before after : MergeState)
    (hprov : DeletionRecordProvenance applied before)
    (hrun :
      events.foldlM
        (fun state event => advanceAppliedEvent state event)
        before = some after) :
    DeletionRecordProvenance applied after := by
  induction events generalizing before with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hprov
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : advanceAppliedEvent before event with
      | none =>
          simp [hstep] at hrun
      | some intermediate =>
          have hrest :
              rest.foldlM
                (fun state event =>
                  advanceAppliedEvent state event)
                intermediate = some after := by
            simpa [hstep] using hrun
          have hmiddle :=
            provenance_advanceAppliedEvent
              applied before intermediate event hprov hstep
          exact ih intermediate hmiddle hrest

-- ============================================================
-- RDP2. Complete prepare changes preserve provenance
-- ============================================================

theorem provenance_changePrepareVersion
    (applied : EventGraph)
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (hprov : DeletionRecordProvenance applied before)
    (hrun :
      changePrepareVersion before applied
        oldVersion newVersion = some after) :
    DeletionRecordProvenance applied after := by
  unfold changePrepareVersion at hrun
  cases hret :
      (eventsToRetreat applied oldVersion newVersion).foldlM
        (fun state event => retreatAppliedEvent state event)
        before with
  | none =>
      simp [hret] at hrun
  | some retreated =>
      have hrest :
          (eventsToAdvance applied oldVersion newVersion).foldlM
            (fun state event => advanceAppliedEvent state event)
            retreated = some after := by
        simpa [hret] using hrun
      have hmiddle :
          DeletionRecordProvenance applied retreated :=
        provenance_retreat_fold applied
          (eventsToRetreat applied oldVersion newVersion)
          before retreated hprov hret
      exact provenance_advance_fold applied
        (eventsToAdvance applied oldVersion newVersion)
        retreated after hmiddle hrest

theorem provenance_prepareForEvent
    (graph applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (next : Event)
    (hprov : DeletionRecordProvenance applied before)
    (hrun :
      prepareForEvent before graph applied
        version next = some after) :
    DeletionRecordProvenance applied after := by
  unfold prepareForEvent at hrun
  by_cases havailable :
      (parentVersionIds graph next).all
        (fun id => applied.any
          (fun event => event.id == id)) = true
  · have hchange :
        changePrepareVersion before applied version
          (parentVersionIds graph next) = some after := by
      simpa [havailable] using hrun
    exact provenance_changePrepareVersion
      applied before after version
      (parentVersionIds graph next)
      hprov hchange
  · simp [havailable] at hrun

-- ============================================================
-- RDP3. Both new-edit operations preserve provenance
-- ============================================================

theorem provenance_applyNewEvent
    (applied : EventGraph)
    (before after : MergeState)
    (next : Event)
    (hprov : DeletionRecordProvenance applied before)
    (hrun : applyNewEvent before next = some after) :
    DeletionRecordProvenance
      (applied ++ [next]) after := by
  cases next with
  | mk id parents op =>
      cases op with
      | insert index value =>
          exact provenance_apply_insertion
            applied before after id parents index value
            hprov (by simpa [applyNewEvent] using hrun)
      | delete index =>
          exact provenance_apply_deletion
            applied before after id parents index
            hprov (by simpa [applyNewEvent] using hrun)

-- ============================================================
-- RDP4. Actual replayOneEvent preserves provenance
-- ============================================================

def ReplayDeletionProvenance
    (ctx : ReplayContext) : Prop :=
  DeletionRecordProvenance ctx.applied ctx.merge

theorem emptyReplayContext_deletion_provenance :
    ReplayDeletionProvenance emptyReplayContext := by
  exact empty_deletion_provenance

theorem provenance_replayOneEvent
    (graph : EventGraph)
    (before after : ReplayContext)
    (next : Event)
    (hprov : ReplayDeletionProvenance before)
    (hrun : replayOneEvent graph before next = some after) :
    ReplayDeletionProvenance after := by
  obtain
    ⟨prepared, merged, hprepare, happly, hafter⟩ :=
      (replayOneEvent_iff_witness
        graph before after next).mp hrun
  have hprepared :
      DeletionRecordProvenance before.applied prepared :=
    provenance_prepareForEvent graph before.applied
      before.merge prepared before.prepareVersion next
      hprov hprepare
  have hmerged :
      DeletionRecordProvenance
        (before.applied ++ [next]) merged :=
    provenance_applyNewEvent
      before.applied prepared merged next
      hprepared happly
  rw [hafter]
  exact hmerged

-- ============================================================
-- RDP5. Every successful replay prefix satisfies provenance
-- ============================================================

theorem provenance_replay_fold
    (graph events : EventGraph)
    (before after : ReplayContext)
    (hprov : ReplayDeletionProvenance before)
    (hrun :
      events.foldlM (replayOneEvent graph) before =
        some after) :
    ReplayDeletionProvenance after := by
  induction events generalizing before with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hprov
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph before event with
      | none =>
          simp [hstep] at hrun
      | some intermediate =>
          have hrest :
              rest.foldlM (replayOneEvent graph) intermediate =
                some after := by
            simpa [hstep] using hrun
          have hmiddle :=
            provenance_replayOneEvent
              graph before intermediate event hprov hstep
          exact ih intermediate hmiddle hrest

theorem replayFold_deletion_provenance
    (graph events : EventGraph)
    (after : ReplayContext)
    (hrun :
      events.foldlM (replayOneEvent graph)
        emptyReplayContext = some after) :
    ReplayDeletionProvenance after := by
  exact provenance_replay_fold graph events
    emptyReplayContext after
    emptyReplayContext_deletion_provenance hrun

/-! ## A replay step keeps recorded deletion IDs unique -/

/-- If the executable deletion lookup returns `none`, no previously recorded
    deletion has that event ID. -/
private theorem find_deletion_none_excludes_id
    (records : List RecordedDeletion) (id : EventId)
    (hfind : records.find? (fun r => r.deletionId == id) = none) :
    ∀ record, record ∈ records → record.deletionId ≠ id := by
  induction records with
  | nil =>
      intro record hrecord
      cases hrecord
  | cons head tail ih =>
      cases hhead : (head.deletionId == id) with
      | true =>
          simp [List.find?, hhead] at hfind
      | false =>
          have htail : tail.find? (fun r => r.deletionId == id) = none := by
            simpa [List.find?, hhead] using hfind
          intro record hrecord
          rcases List.mem_cons.mp hrecord with hfirst | hrest
          · subst record
            intro heq
            have htrue : (head.deletionId == id) = true := by
              rw [heq]
              cases id with
              | mk replica seq =>
                  change (replica == replica && seq == seq) = true
                  simp
            rw [hhead] at htrue
            cases htrue
          · exact ih htail record hrest

/-- The `none` result of `recordedDeletionTarget` excludes all recorded IDs,
    not just the first matching record. -/
theorem missing_recorded_deletion_id_is_fresh
    (state : MergeState) (id : EventId)
    (hnone : recordedDeletionTarget state id = none) :
    ∀ record, record ∈ state.deletions → record.deletionId ≠ id := by
  have hfind :
      state.deletions.find? (fun r => r.deletionId == id) = none := by
    cases hf : state.deletions.find? (fun r => r.deletionId == id) with
    | none => rfl
    | some r =>
        have hcontra : False := by
          simp [recordedDeletionTarget, hf] at hnone
        exact False.elim hcontra
  exact find_deletion_none_excludes_id state.deletions id hfind

/-- Successful application of a fresh deletion preserves uniqueness of all
    recorded deletion event IDs. This uses the actual duplicate-ID guard. -/
theorem unique_recorded_ids_apply_new_deletion
    (before after : MergeState) (id : EventId) (index : Nat)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : applyNewDeletion before id index = some after) :
    UniqueRecordedDeletionIds after := by
  have hdup : (recordedDeletionTarget before id).isSome = false := by
    cases h : (recordedDeletionTarget before id).isSome with
    | false => rfl
    | true =>
        simp [applyNewDeletion, h] at hrun
  have hnone : recordedDeletionTarget before id = none := by
    cases h : recordedDeletionTarget before id with
    | none => rfl
    | some target =>
        simp [h] at hdup
  have hfresh : ∀ record, record ∈ before.deletions →
      record.deletionId ≠ id :=
    missing_recorded_deletion_id_is_fresh before id hnone
  obtain ⟨record, hshape, hid⟩ :=
    applyNewDeletion_record_shape before after id index hrun
  have hnot : record.deletionId ∉
      before.deletions.map RecordedDeletion.deletionId := by
    intro hmem
    obtain ⟨previous, hprevious, heq⟩ := List.mem_map.mp hmem
    exact (hfresh previous hprevious) (heq.trans hid)
  change (after.deletions.map RecordedDeletion.deletionId).Nodup
  rw [hshape]
  change (record.deletionId ::
    before.deletions.map RecordedDeletion.deletionId).Nodup
  exact List.nodup_cons.mpr ⟨hnot, hunique⟩

/-- Applying a new event preserves deletion-ID uniqueness. Insertions retain
    the log; successful deletions enforce a fresh deletion event ID. -/
theorem unique_recorded_ids_apply_new_event
    (before after : MergeState) (event : Event)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : applyNewEvent before event = some after) :
    UniqueRecordedDeletionIds after := by
  cases hop : event.op with
  | insert index value =>
      have hinsertion :
          applyNewInsertion before event.id index value = some after := by
        simpa [applyNewEvent, hop] using hrun
      exact unique_recorded_ids_same_records before after hunique
        (applyNewInsertion_preserves_records
          before after event.id index value hinsertion)
  | delete index =>
      have hdeletion :
          applyNewDeletion before event.id index = some after := by
        simpa [applyNewEvent, hop] using hrun
      exact unique_recorded_ids_apply_new_deletion
        before after event.id index hunique hdeletion

/-- A complete successful replay step preserves deletion-ID uniqueness,
    including the intervening retreat/advance preparation phase. -/
theorem unique_recorded_ids_replay_one_event
    (graph : EventGraph) (before after : ReplayContext) (event : Event)
    (hunique : UniqueRecordedDeletionIds before.merge)
    (hrun : replayOneEvent graph before event = some after) :
    UniqueRecordedDeletionIds after.merge := by
  obtain ⟨prepared, _, happly, hrecords⟩ :=
    replayOneEvent_preparation_preserves_deletion_records
      graph before after event hrun
  have hprepared : UniqueRecordedDeletionIds prepared :=
    unique_recorded_ids_same_records
      before.merge prepared hunique hrecords
  exact unique_recorded_ids_apply_new_event
    prepared after.merge event hprepared happly

end EgWalker
