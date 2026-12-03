import EgWalker.Proofs.Replay.AppliedTransitionCounts

/-!
# One-event deletion version changes

The prepare version may change the membership of one deletion event while the
merge state keeps its stored deletion records. This module discharges the
unrelated-item and unrelated-record hypotheses of the existing scoped-count
invariant from actual event identity, insertion provenance, unique recorded
IDs, and the one-event membership change.

It does not assume or prove that every scheduler prefix is an atomic version
change, or that the changed target's new count is correct. Those are separate
reachable-state and arithmetic obligations.
-/

namespace EgWalker

/-- Every event ID except `changed` has identical membership in two versions. -/
def OnlyEventMembershipChanges
    (oldVersion newVersion : List EventId) (changed : EventId) : Prop :=
  forall id, id ≠ changed ->
    oldVersion.contains id = newVersion.contains id

/-- In a unique-ID event graph, an allocated insertion cannot have the ID of
    a known deletion event. This uses the actual insertion-origin invariant. -/
theorem insertion_item_id_ne_deletion_event_id
    (applied : EventGraph) (state : MergeState)
    (hunique : UniqueIds applied)
    (horigins : InsertionItemProvenance applied state)
    (event : Event)
    (hevent : event ∈ applied)
    (index : Nat) (hdelete : event.op = .delete index)
    (item : MergeItem) (hitem : item ∈ state.items) :
    item.id ≠ event.id := by
  obtain ⟨origin, horigin, horiginId, position, value, hop⟩ :=
    horigins item hitem
  intro hcollision
  have hid : origin.id = event.id := horiginId.trans hcollision
  have heq : origin = event :=
    graph_event_eq_of_id applied hunique origin event
      horigin hevent hid
  rw [heq, hdelete] at hop
  cases hop

/-- Unrelated insertion identities cannot gain or lose version membership
    during a one-deletion-event version change. -/
theorem other_insertions_stable_at_deletion_step
    (applied : EventGraph) (before : MergeState)
    (oldVersion newVersion : List EventId)
    (event : Event) (index : Nat)
    (hunique : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion event.id) :
    ∀ item, item ∈ before.items →
      oldVersion.contains item.id = newVersion.contains item.id := by
  intro item hitem
  apply hstep item.id
  exact insertion_item_id_ne_deletion_event_id
    applied before hunique horigins event hevent index hdelete item hitem

/-- Unrelated recorded deletions have unchanged membership; the unique-ID
    lookup ensures a changed deletion event can only target `target`. -/
theorem other_deletions_stable_at_step
    (before : MergeState)
    (oldVersion newVersion : List EventId)
    (changed target : EventId)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion changed)
    (hunique : UniqueRecordedDeletionIds before)
    (hlookup : recordedDeletionTarget before changed = some target) :
    ∀ record, record ∈ before.deletions →
      record.targetId ≠ target →
      oldVersion.contains record.deletionId =
        newVersion.contains record.deletionId := by
  have hcoherent := recorded_target_coherent_of_unique_ids
    before changed target hunique hlookup
  intro record hrecord hother
  apply hstep record.deletionId
  intro heq
  exact hother (hcoherent record hrecord heq)

/-- A successful executable deletion retreat preserves the whole prepare
    count invariant, once the changed target's arithmetic equation is proved.
    The other-item and other-deletion hypotheses are now consequences of
    event provenance, unique IDs, and the single-event version delta. -/
theorem retreatAppliedDeletion_atomic_count_invariant
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event) (index : Nat)
    (oldVersion newVersion : List EventId)
    (target : EventId)
    (hunique : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hdeletionUnique : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : retreatAppliedEvent before event = some after)
    (hlookup : recordedDeletionTarget before event.id = some target)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion event.id)
    (hbefore : PrepareStateMatchesVersion before oldVersion)
    (htarget : ∀ item, item ∈ after.items → item.id = target →
      item.prepareCount = expectedPrepareCount after newVersion item) :
    PrepareStateMatchesVersion after newVersion := by
  have hrecorded : retreatRecordedDeletion before event.id = some after := by
    simpa [retreatAppliedEvent, hdelete] using hrun
  obtain ⟨found, hfound, hotherItems⟩ :=
    recordedRetreat_preserves_other_items before after event.id hrecorded
  rw [hlookup] at hfound
  cases hfound
  have hotherVersions :
      ∀ item, item ∈ after.items → item.id ≠ target →
        oldVersion.contains item.id = newVersion.contains item.id := by
    intro item hmem hother
    exact other_insertions_stable_at_deletion_step
      applied before oldVersion newVersion event index
      hunique horigins hevent hdelete hstep
      item (hotherItems item hmem hother)
  have hotherDeletions :=
    other_deletions_stable_at_step before oldVersion newVersion
      event.id target hstep hdeletionUnique hlookup
  exact recordedRetreat_preserves_scoped_invariant
    before after event.id target oldVersion newVersion
    hrecorded hlookup hbefore htarget hotherVersions hotherDeletions

/-- Advance has the same whole-state preservation law, with the target's
    counter increasing instead of decreasing. -/
theorem advanceAppliedDeletion_atomic_count_invariant
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event) (index : Nat)
    (oldVersion newVersion : List EventId)
    (target : EventId)
    (hunique : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hdeletionUnique : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : advanceAppliedEvent before event = some after)
    (hlookup : recordedDeletionTarget before event.id = some target)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion event.id)
    (hbefore : PrepareStateMatchesVersion before oldVersion)
    (htarget : ∀ item, item ∈ after.items → item.id = target →
      item.prepareCount = expectedPrepareCount after newVersion item) :
    PrepareStateMatchesVersion after newVersion := by
  have hrecorded : advanceRecordedDeletion before event.id = some after := by
    simpa [advanceAppliedEvent, hdelete] using hrun
  obtain ⟨found, hfound, hotherItems⟩ :=
    recordedAdvance_preserves_other_items before after event.id hrecorded
  rw [hlookup] at hfound
  cases hfound
  have hotherVersions :
      ∀ item, item ∈ after.items → item.id ≠ target →
        oldVersion.contains item.id = newVersion.contains item.id := by
    intro item hmem hother
    exact other_insertions_stable_at_deletion_step
      applied before oldVersion newVersion event index
      hunique horigins hevent hdelete hstep
      item (hotherItems item hmem hother)
  have hotherDeletions :=
    other_deletions_stable_at_step before oldVersion newVersion
      event.id target hstep hdeletionUnique hlookup
  exact recordedAdvance_preserves_scoped_invariant
    before after event.id target oldVersion newVersion
    hrecorded hlookup hbefore htarget hotherVersions hotherDeletions


/-! ## Uniqueness is a persistent deletion-log invariant -/

/-- Neither retreat nor advance creates or removes a deletion record. -/
theorem unique_recorded_ids_retreat
    (before after : MergeState) (event : Event)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : retreatAppliedEvent before event = some after) :
    UniqueRecordedDeletionIds after := by
  exact unique_recorded_ids_same_records before after hunique
    (retreatAppliedEvent_preserves_records before after event hrun)

theorem unique_recorded_ids_advance
    (before after : MergeState) (event : Event)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : advanceAppliedEvent before event = some after) :
    UniqueRecordedDeletionIds after := by
  exact unique_recorded_ids_same_records before after hunique
    (advanceAppliedEvent_preserves_records before after event hrun)

/-- Full prepare-version reconstruction preserves the deletion-ID invariant. -/
theorem unique_recorded_ids_change_prepare
    (before after : MergeState) (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : changePrepareVersion before applied oldVersion newVersion = some after) :
    UniqueRecordedDeletionIds after := by
  exact unique_recorded_ids_same_records before after hunique
    (changePrepareVersion_preserves_records before after applied
      oldVersion newVersion hrun)

/-- Preparing for an event never introduces duplicate deletion IDs. -/
theorem unique_recorded_ids_prepare_for_event
    (before after : MergeState) (graph applied : EventGraph)
    (currentVersion : List EventId) (next : Event)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : prepareForEvent before graph applied currentVersion next = some after) :
    UniqueRecordedDeletionIds after := by
  exact unique_recorded_ids_same_records before after hunique
    (prepareForEvent_preserves_records before after graph applied
      currentVersion next hrun)




/-! ## Unique deletion IDs throughout complete replay -/

/-- No successful finite replay prefix can contain two deletion records with
    the same event ID. This needs no replay-readiness assumptions. -/
theorem unique_recorded_ids_replay_prefix
    (graph events : EventGraph) (result : ReplayContext)
    (hrun :
      events.foldlM (replayOneEvent graph)
        emptyReplayContext = some result) :
    UniqueRecordedDeletionIds result.merge := by
  let property : ReplayContext → Prop :=
    fun ctx => UniqueRecordedDeletionIds ctx.merge
  apply foldlM_preserves_property
    events (replayOneEvent graph) property
    (by
      intro before after event hbefore hstep
      exact unique_recorded_ids_replay_one_event
        graph before after event hbefore hstep)
    emptyReplayContext result
    (by
      change UniqueRecordedDeletionIds emptyMergeState
      exact empty_unique_recorded_deletion_ids)
    hrun

/-- Consequently, every successful complete executable baseline replay has
    a deletion log with unique IDs, regardless of event scheduling. -/
theorem unique_recorded_ids_replay_state
    (graph : EventGraph) (state : MergeState)
    (hrun : replayEgWalkerState graph = some state) :
    UniqueRecordedDeletionIds state := by
  unfold replayEgWalkerState at hrun
  cases htop : topologicalEvents graph with
  | none =>
      simp [htop] at hrun
  | some schedule =>
      cases hfold :
          schedule.foldlM (replayOneEvent graph)
            emptyReplayContext with
      | none =>
          simp [htop, hfold] at hrun
      | some result =>
          simp [htop, hfold] at hrun
          cases hrun
          exact unique_recorded_ids_replay_prefix
            graph schedule result hfold

/-! ## One-event version change for advancement -/

/-- Advancing one event changes membership of no other event ID. -/
theorem advance_version_step_only_changes_own_id
    (version : List EventId) (event : Event) :
    OnlyEventMembershipChanges
      version (advanceVersionStep version event) event.id := by
  intro id hne
  exact (insertion_contains_cons_of_ne
    version event.id id hne).symm

/-- In a deletion advance, the explicit version-step construction already
    supplies the unrelated-membership premise. The changed target's expected
    count equation is still a separate arithmetic obligation. -/
theorem advanceAppliedDeletion_version_step_count_invariant
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event) (index : Nat)
    (oldVersion : List EventId) (target : EventId)
    (hunique : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hdeletionUnique : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : advanceAppliedEvent before event = some after)
    (hlookup : recordedDeletionTarget before event.id = some target)
    (hbefore : PrepareStateMatchesVersion before oldVersion)
    (htarget : ∀ item, item ∈ after.items → item.id = target →
      item.prepareCount = expectedPrepareCount after
        (advanceVersionStep oldVersion event) item) :
    PrepareStateMatchesVersion after
      (advanceVersionStep oldVersion event) := by
  exact advanceAppliedDeletion_atomic_count_invariant
    applied before after event index
    oldVersion (advanceVersionStep oldVersion event) target
    hunique horigins hdeletionUnique hevent hdelete hrun hlookup
    (advance_version_step_only_changes_own_id oldVersion event)
    hbefore htarget


end EgWalker
