import EgWalker.Proofs.Replay.InsertionInvariants

/-!
# TargetValidity

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Deletion target validity

Every stored deletion record must target an existing
insertion item.

This strengthens deletion-ID provenance with
validity of the deletion's target.

No sorry statements or new axioms.
-/

def DeletionTargetsAllocated
    (state : MergeState) : Prop :=
  forall record, record ∈ state.deletions →
    exists item, item ∈ state.items ∧
      item.id = record.targetId

theorem empty_deletion_targets_allocated :
    DeletionTargetsAllocated emptyMergeState := by
  intro record hrecord
  simp [emptyMergeState] at hrecord

theorem deletion_target_has_item
    (state : MergeState)
    (record : RecordedDeletion)
    (hvalid : DeletionTargetsAllocated state)
    (hrecord : record ∈ state.deletions) :
    exists item, item ∈ state.items ∧
      item.id = record.targetId := by
  exact hvalid record hrecord

/--
If deletion targets refer to allocated insertion items,
and those items have valid provenance, each target ID
belongs to a previously applied insertion event.
-/
theorem deletion_target_has_insertion_origin
    (applied : EventGraph)
    (state : MergeState)
    (record : RecordedDeletion)
    (hvalid : DeletionTargetsAllocated state)
    (hprov : InsertionItemProvenance applied state)
    (hrecord : record ∈ state.deletions) :
    exists event, event ∈ applied ∧
      event.id = record.targetId ∧
      (exists index value,
        event.op = .insert index value) := by
  obtain ⟨item, hitem, hid⟩ :=
    hvalid record hrecord
  obtain ⟨event, hevent, heq, hop⟩ :=
    hprov item hitem
  exact ⟨event, hevent, heq.trans hid, hop⟩


/-!
# Deletion target validity across list insertion

Adding a new insertion item cannot invalidate existing
deletion targets, because existing items remain allocated.

No sorry statements or new axioms.
-/

/--
When an insertion adds a new item and preserves
deletion records, all existing deletion targets remain
backed by allocated insertion items.
-/
theorem deletionTargets_insertIdx
    (before after : MergeState)
    (newItem : MergeItem)
    (position : Nat)
    (hvalid : DeletionTargetsAllocated before)
    (hitems :
      after.items =
        before.items.insertIdx position newItem)
    (hrecords :
      after.deletions = before.deletions) :
    DeletionTargetsAllocated after := by
  intro record hrecord
  have hold : record ∈ before.deletions := by
    rw [← hrecords]
    exact hrecord
  obtain ⟨item, hitem, hid⟩ :=
    hvalid record hold
  refine ⟨item, ?_, hid⟩
  rw [hitems]
  exact insertion_old_item_mem_insertIdx
    before.items position newItem item hitem

/--
Insertion preserves target validity together with
insertion-item provenance.
-/
theorem insertion_preserves_target_and_item_provenance
    (applied : EventGraph)
    (before after : MergeState)
    (next : Event)
    (newItem : MergeItem)
    (position : Nat)
    (hvalid : DeletionTargetsAllocated before)
    (hprov : InsertionItemProvenance applied before)
    (hid : newItem.id = next.id)
    (hop : exists index value,
      next.op = .insert index value)
    (hitems :
      after.items =
        before.items.insertIdx position newItem)
    (hrecords :
      after.deletions = before.deletions) :
    DeletionTargetsAllocated after ∧
    InsertionItemProvenance
      (applied ++ [next]) after := by
  constructor
  · exact deletionTargets_insertIdx
      before after newItem position
      hvalid hitems hrecords
  · exact insertion_item_provenance_insertIdx
      applied before after next newItem position
      hprov hid hop hitems


/-!
# Target validity for the executable insertion handler

The executable shape theorem lets us remove the
assumed List.insertIdx shape from target preservation.

No sorry statements or new axioms.
-/

/--
Successful applyNewInsertion preserves the validity
of all existing deletion targets.
-/
theorem applyNewInsertion_preserves_targets
    (before after : MergeState)
    (id : EventId)
    (index : Nat)
    (value : Char)
    (hvalid : DeletionTargetsAllocated before)
    (hrun :
      applyNewInsertion before id index value =
        some after) :
    DeletionTargetsAllocated after := by
  obtain
    ⟨newItem, position, hitems,
      hrecords, _, _, _⟩ :=
    applyNewInsertion_execution_shape
      before after id index value hrun
  exact deletionTargets_insertIdx
    before after newItem position
    hvalid hitems hrecords

/--
Target validity also survives the insertion branch
of applyNewEvent, the function used by replayOneEvent.
-/
theorem applyNewEvent_insertion_preserves_targets
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hvalid : DeletionTargetsAllocated before)
    (hrun :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } =
        some after) :
    DeletionTargetsAllocated after := by
  have hinsertion :
      applyNewInsertion before id index value =
        some after := by
    simpa [applyNewEvent] using hrun
  exact applyNewInsertion_preserves_targets
    before after id index value hvalid hinsertion


/-!
# Excluding future insertion IDs from deletion targets

Given target validity and insertion-item provenance,
scheduler freshness excludes deletion records that
target the next event's ID.

These validity assumptions are explicit. Their
preservation throughout replay is a separate obligation.

No sorry statements or new axioms.
-/

/--
A fresh event ID cannot be a deletion target when
all targets correspond to previously applied insertions.
-/
theorem valid_deletion_targets_exclude_fresh_id
    (applied : EventGraph)
    (state : MergeState)
    (next : Event)
    (hvalid : DeletionTargetsAllocated state)
    (hprov : InsertionItemProvenance applied state)
    (hfresh :
      forall prior, prior ∈ applied →
        prior.id ≠ next.id) :
    forall record,
      record ∈ state.deletions →
        record.targetId ≠ next.id := by
  intro record hrecord
  obtain ⟨prior, hprior, hid, _⟩ :=
    deletion_target_has_insertion_origin
      applied state record hvalid hprov hrecord
  intro heq
  exact hfresh prior hprior (hid.trans heq)

/--
The same exclusion holds for an actual prepared state
at a scheduled replay position, provided target and
insertion-item validity hold for that prepared state.
-/
theorem scheduledPrepared_no_future_target
    (graph schedule before after : EventGraph)
    (next : Event)
    (ctx : ReplayContext)
    (prepared : MergeState)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ next :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hvalid : DeletionTargetsAllocated prepared)
    (hprov :
      InsertionItemProvenance ctx.applied prepared) :
    forall record,
      record ∈ prepared.deletions →
        record.targetId ≠ next.id := by
  have hfresh :
      forall prior,
        prior ∈ ctx.applied →
          prior.id ≠ next.id :=
    scheduledReplay_next_fresh
      graph schedule before after next ctx
      hschedule hsplit hrun
  exact valid_deletion_targets_exclude_fresh_id
    ctx.applied prepared next hvalid hprov hfresh


/-!
# Scheduled insertion invariant bridge

Combine:
1. scheduler freshness;
2. deletion-ID provenance after preparation;
3. deletion-target validity;
4. insertion-item provenance;
5. executable insertion correctness.

The result covers the actual scheduled insertion step.

It assumes the prepared state satisfies:
* insertion-item provenance;
* deletion-target validity;
* the expected prepare-count invariant.

Proving these premises for all reachable prepared
states remains the next replay-invariant obligation.

No sorry statements or new axioms.
-/

/--
For a valid prepared state at a scheduled insertion,
successful application preserves insertion provenance,
deletion-target validity, and correct prepare counts.
-/
theorem scheduledInsertion_preserves_all_three
    (graph schedule before after : EventGraph)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (ctx : ReplayContext)
    (prepared merged : MergeState)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++
        { id := id, parents := parents,
          op := .insert index value } :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion
        { id := id, parents := parents,
          op := .insert index value } = some prepared)
    (hvalid : DeletionTargetsAllocated prepared)
    (hprov :
      InsertionItemProvenance ctx.applied prepared)
    (hmatch :
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph
          { id := id, parents := parents,
            op := .insert index value }))
    (happly :
      applyNewEvent prepared
        { id := id, parents := parents,
          op := .insert index value } = some merged) :
    InsertionItemProvenance
      (ctx.applied ++
        [{ id := id, parents := parents,
           op := .insert index value }]) merged ∧
    DeletionTargetsAllocated merged ∧
    PrepareStateMatchesVersion merged
      (id :: parentVersionIds graph
        { id := id, parents := parents,
          op := .insert index value }) := by

  let next : Event :=
    { id := id, parents := parents,
      op := .insert index value }

  have hfresh :
      forall prior, prior ∈ ctx.applied →
        prior.id ≠ id := by
    exact scheduledReplay_next_fresh
      graph schedule before after next ctx
      hschedule hsplit hrun

  have hdeletionFresh :
      forall record,
        record ∈ prepared.deletions →
        record.deletionId ≠ id := by
    exact scheduledPrepared_no_future_deletion_id
      graph schedule before after next ctx prepared
      hschedule hsplit hrun hprepare

  have hnoTarget :
      forall record,
        record ∈ prepared.deletions →
        record.targetId ≠ id := by
    exact scheduledPrepared_no_future_target
      graph schedule before after next ctx prepared
      hschedule hsplit hrun hvalid hprov

  have hinsert :
      InsertionItemProvenance
        (ctx.applied ++ [next]) merged ∧
      PrepareStateMatchesVersion merged
        (id :: parentVersionIds graph next) :=
    applyNewEvent_insertion_preserves_invariants
      ctx.applied prepared merged
      (parentVersionIds graph next)
      id parents index value
      hprov hmatch hfresh
      hdeletionFresh hnoTarget happly

  have htargets :
      DeletionTargetsAllocated merged :=
    applyNewEvent_insertion_preserves_targets
      prepared merged id parents index value
      hvalid happly

  exact ⟨hinsert.1, htargets, hinsert.2⟩

end EgWalker
