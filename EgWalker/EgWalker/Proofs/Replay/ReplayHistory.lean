import EgWalker.Proofs.Replay.DeletionAndReplaySteps

/-!
# ReplayHistory

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Replay-prefix induction for provenance and targets

Starting from the empty replay context, every
successful step preserves both invariants when its
insertion-specific readiness obligations are met.

This theorem lifts the per-event proof to arbitrary
finite replay prefixes.

The next milestone is to discharge readiness from
the scheduler and prepare-count laws themselves.

No sorry declarations or new axioms.
-/

theorem replayPrefix_preserves_origins_if_ready
    (graph events : EventGraph)
    (result : ReplayContext)
    (hready :
      ∀ (ctx nextCtx : ReplayContext) (next : Event),
        ReplayContextHasOrigins ctx →
        replayOneEvent graph ctx next = some nextCtx →
        ReplayInsertionReady graph ctx next)
    (hrun :
      events.foldlM (replayOneEvent graph)
        emptyReplayContext = some result) :
    ReplayContextHasOrigins result := by

  apply foldlM_preserves_property
    events
    (replayOneEvent graph)
    ReplayContextHasOrigins
    (by
      intro ctx nextCtx next hctx hstep
      exact replayOneEvent_preserves_origins_if_ready
        graph ctx nextCtx next hctx
        (hready ctx nextCtx next hctx hstep)
        hstep)
    emptyReplayContext result
    emptyReplayContext_has_origins
    hrun

theorem replayScheduled_preserves_origins_if_ready
    (graph schedule : EventGraph)
    (result : ReplayContext)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hready :
      ∀ (ctx nextCtx : ReplayContext) (next : Event),
        ReplayContextHasOrigins ctx →
        replayOneEvent graph ctx next = some nextCtx →
        ReplayInsertionReady graph ctx next)
    (hrun :
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some result) :
    ReplayContextHasOrigins result := by
  exact replayPrefix_preserves_origins_if_ready
    graph schedule result hready hrun


/-!
# Deletion records stay fixed during prepare folds

Both retreat and advance change temporary counters
but preserve the deletion-record list.

No new axioms or sorry declarations.
-/

theorem retreatFold_same_records
    (events : EventGraph)
    (before after : MergeState)
    (hrun :
      events.foldlM
        (fun state event => retreatAppliedEvent state event)
        before = some after) :
    after.deletions = before.deletions := by

  let property : MergeState → Prop :=
    fun state => state.deletions = before.deletions

  have hstep :
      ∀ (s t : MergeState) (e : Event),
        property s →
        retreatAppliedEvent s e = some t →
        property t := by
    intro s t e hs hrunStep
    change s.deletions = before.deletions at hs
    change t.deletions = before.deletions
    calc
      t.deletions = s.deletions :=
        retreatAppliedEvent_preserves_records s t e hrunStep
      _ = before.deletions := hs

  exact foldlM_preserves_property
    events
    (fun state event => retreatAppliedEvent state event)
    property hstep before after rfl hrun

theorem advanceFold_same_records
    (events : EventGraph)
    (before after : MergeState)
    (hrun :
      events.foldlM
        (fun state event => advanceAppliedEvent state event)
        before = some after) :
    after.deletions = before.deletions := by

  let property : MergeState → Prop :=
    fun state => state.deletions = before.deletions

  have hstep :
      ∀ (s t : MergeState) (e : Event),
        property s →
        advanceAppliedEvent s e = some t →
        property t := by
    intro s t e hs hrunStep
    change s.deletions = before.deletions at hs
    change t.deletions = before.deletions
    calc
      t.deletions = s.deletions :=
        advanceAppliedEvent_preserves_records s t e hrunStep
      _ = before.deletions := hs

  exact foldlM_preserves_property
    events
    (fun state event => advanceAppliedEvent state event)
    property hstep before after rfl hrun


/-!
# Record stability through complete preparation

Composing the retreat and advance folds preserves
the deletion-record list exactly.

No new axioms or sorry declarations.
-/

theorem changePrepareVersion_same_records
    (before after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hrun :
      changePrepareVersion before applied
        oldVersion newVersion = some after) :
    after.deletions = before.deletions :=
  changePrepareVersion_preserves_records before after applied oldVersion newVersion hrun

theorem prepareForEvent_same_records
    (before after : MergeState)
    (graph applied : EventGraph)
    (version : List EventId)
    (next : Event)
    (hrun :
      prepareForEvent before graph applied
        version next = some after) :
    after.deletions = before.deletions :=
  prepareForEvent_preserves_records before after graph applied version next hrun


/-!
# Recorded deletion IDs originate in applied history

A deletion record is valid with respect to applied
history when its deletion ID belongs to an already
applied event.

This is deliberately weaker than full deletion-event
provenance: it records exactly the property needed
for future-ID exclusion.

No new axioms or sorry declarations.
-/

def DeletionIdsInHistory
    (applied : EventGraph)
    (state : MergeState) : Prop :=
  ∀ record, record ∈ state.deletions →
    ∃ event, event ∈ applied ∧
      event.id = record.deletionId

theorem empty_deletion_ids_in_history :
    DeletionIdsInHistory [] emptyMergeState := by
  intro record hrecord
  simp [emptyMergeState] at hrecord

theorem deletion_ids_in_history_same_records
    (applied : EventGraph)
    (before after : MergeState)
    (hhistory : DeletionIdsInHistory applied before)
    (hrecords : after.deletions = before.deletions) :
    DeletionIdsInHistory applied after := by
  intro record hrecord
  apply hhistory record
  rw [← hrecords]
  exact hrecord

theorem deletion_ids_in_history_exclude_fresh
    (applied : EventGraph)
    (state : MergeState)
    (next : Event)
    (hhistory : DeletionIdsInHistory applied state)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id) :
    ∀ record, record ∈ state.deletions →
      record.deletionId ≠ next.id := by
  intro record hrecord
  obtain ⟨prior, hprior, hid⟩ :=
    hhistory record hrecord
  intro heq
  exact hfresh prior hprior (hid.trans heq)


/-!
# Deletion-ID history survives preparation

Preparing a different causal version changes neither
the stored deletion records nor their recorded IDs.

No new axioms or sorry declarations.
-/

theorem prepareForEvent_preserves_deletion_history
    (graph applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (next : Event)
    (hhistory : DeletionIdsInHistory applied before)
    (hprepare :
      prepareForEvent before graph applied
        version next = some after) :
    DeletionIdsInHistory applied after := by

  exact deletion_ids_in_history_same_records
    applied before after hhistory
    (prepareForEvent_same_records
      before after graph applied version next hprepare)

theorem prepared_deletion_ids_exclude_fresh
    (graph applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (next : Event)
    (hhistory : DeletionIdsInHistory applied before)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id)
    (hprepare :
      prepareForEvent before graph applied
        version next = some after) :
    ∀ record, record ∈ after.deletions →
      record.deletionId ≠ next.id := by

  have hprepared :
      DeletionIdsInHistory applied after :=
    prepareForEvent_preserves_deletion_history
      graph applied before after version
      next hhistory hprepare

  exact deletion_ids_in_history_exclude_fresh
    applied after next hprepared hfresh


/-!
# Reduce insertion readiness to history and count correctness

Previously, ReplayInsertionReady demanded:
1. event-ID freshness;
2. prepare-count correctness;
3. deletion-ID freshness after preparation.

Here condition 3 follows from condition 1 together
with deletion-ID history in the original context.

The count-correctness premise remains explicit.

No new axioms or sorry declarations.
-/

theorem replayInsertionReady_from_history_and_counts
    (graph : EventGraph)
    (ctx : ReplayContext)
    (next : Event)
    (hhistory :
      DeletionIdsInHistory ctx.applied ctx.merge)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ next.id)
    (hcounts :
      ∀ (index : Nat) (value : Char)
        (prepared : MergeState),
        next.op = .insert index value →
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion next = some prepared →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph next)) :
    ReplayInsertionReady graph ctx next := by

  intro index value prepared hop hprepare

  have hcount :
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph next) :=
    hcounts index value prepared hop hprepare

  have hdeletionFresh :
      ∀ record, record ∈ prepared.deletions →
        record.deletionId ≠ next.id :=
    prepared_deletion_ids_exclude_fresh
      graph ctx.applied ctx.merge prepared
      ctx.prepareVersion next
      hhistory hfresh hprepare

  exact ⟨hfresh, hcount, hdeletionFresh⟩

theorem replayOneEvent_preserves_origins_from_history_and_counts
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hvalid : ReplayContextHasOrigins ctx)
    (hhistory :
      DeletionIdsInHistory ctx.applied ctx.merge)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ next.id)
    (hcounts :
      ∀ (index : Nat) (value : Char)
        (prepared : MergeState),
        next.op = .insert index value →
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion next = some prepared →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph next))
    (hrun :
      replayOneEvent graph ctx next = some result) :
    ReplayContextHasOrigins result := by

  have hready :
      ReplayInsertionReady graph ctx next :=
    replayInsertionReady_from_history_and_counts
      graph ctx next hhistory hfresh hcounts

  exact replayOneEvent_preserves_origins_if_ready
    graph ctx result next hvalid hready hrun


/-!
# Deletion-ID history across insertion

An insertion does not create deletion records.
Existing deletion records retain their origins
in the previously applied event history.

No sorry declarations or new axioms.
-/

theorem insertion_preserves_deletion_id_history
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hhistory :
      DeletionIdsInHistory applied before)
    (hrun :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    DeletionIdsInHistory
      (applied ++
        [{ id := id, parents := parents,
           op := .insert index value }]) after := by

  have hrecords :
      after.deletions = before.deletions :=
    applyNewEvent_insertion_preserves_records
      before after id parents index value hrun

  intro record hrecord

  have hold : record ∈ before.deletions := by
    rw [← hrecords]
    exact hrecord

  obtain ⟨origin, horigin, hid⟩ :=
    hhistory record hold

  refine ⟨origin, ?_, hid⟩
  exact List.mem_append.mpr (Or.inl horigin)


/-!
# Deletion-ID history across deletion application

A successful deletion prepends one record whose
deletion ID equals the event just applied.

Older records retain their existing origins.

No sorry declarations or new axioms.
-/

theorem deletion_preserves_deletion_id_history
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hhistory :
      DeletionIdsInHistory applied before)
    (hrun :
      applyNewEvent before
        { id := id, parents := parents,
          op := .delete index } = some after) :
    DeletionIdsInHistory
      (applied ++
        [{ id := id, parents := parents,
           op := .delete index }]) after := by

  have hdelete :
      applyNewDeletion before id index = some after := by
    simpa [applyNewEvent] using hrun

  obtain ⟨record, item, updated,
    hid, _, _, _, _, hrecords⟩ :=
    applyNewDeletion_execution_shape
      before after id index hdelete

  intro existing hexisting
  rw [hrecords] at hexisting

  rcases List.mem_cons.mp hexisting with hnew | hold

  · subst existing
    refine ⟨
      { id := id, parents := parents,
        op := .delete index },
      ?_, ?_⟩
    · exact List.mem_append.mpr
        (Or.inr (List.mem_singleton_self _))
    · exact hid.symm

  · obtain ⟨origin, horigin, horiginId⟩ :=
      hhistory existing hold
    refine ⟨origin, ?_, horiginId⟩
    exact List.mem_append.mpr (Or.inl horigin)


/-!
# Deletion-ID history across prepare and apply

Preparation preserves deletion records.

Each successful application either:
* inserts a new item without adding deletion records;
* deletes an item, recording the new deletion event.

No sorry declarations or new axioms.
-/

theorem applyNewEvent_preserves_deletion_id_history
    (applied : EventGraph)
    (before after : MergeState)
    (next : Event)
    (hhistory :
      DeletionIdsInHistory applied before)
    (hrun :
      applyNewEvent before next = some after) :
    DeletionIdsInHistory
      (applied ++ [next]) after := by

  cases next with
  | mk id parents op =>
      cases op with

      | insert index value =>
          exact insertion_preserves_deletion_id_history
            applied before after
            id parents index value
            hhistory hrun

      | delete index =>
          exact deletion_preserves_deletion_id_history
            applied before after
            id parents index
            hhistory hrun

theorem prepared_application_preserves_deletion_id_history
    (graph applied : EventGraph)
    (before prepared after : MergeState)
    (version : List EventId)
    (next : Event)
    (hhistory :
      DeletionIdsInHistory applied before)
    (hprepare :
      prepareForEvent before graph applied
        version next = some prepared)
    (happly :
      applyNewEvent prepared next = some after) :
    DeletionIdsInHistory
      (applied ++ [next]) after := by

  have hprepared :
      DeletionIdsInHistory applied prepared :=
    prepareForEvent_preserves_deletion_history
      graph applied before prepared
      version next hhistory hprepare

  exact applyNewEvent_preserves_deletion_id_history
    applied prepared after next
    hprepared happly


/-!
# Deletion-ID history across one replay step

Unlike the insertion-count invariant, this history
property needs no count-correctness or freshness
premises beyond successful execution.

No sorry declarations or new axioms.
-/

theorem replayOneEvent_preserves_deletion_id_history
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hhistory :
      DeletionIdsInHistory ctx.applied ctx.merge)
    (hrun :
      replayOneEvent graph ctx next = some result) :
    DeletionIdsInHistory
      result.applied result.merge := by

  obtain ⟨prepared, merged,
    hprepare, happly, hmerge, happlied, _⟩ :=
    replayOneEvent_execution_shape
      graph ctx result next hrun

  have hpreserved :
      DeletionIdsInHistory
        (ctx.applied ++ [next]) merged :=
    prepared_application_preserves_deletion_id_history
      graph ctx.applied ctx.merge prepared merged
      ctx.prepareVersion next hhistory
      hprepare happly

  rw [hmerge, happlied]
  exact hpreserved

/--
A replay context has the two provenance/target
invariants together with deletion-ID history.
-/
def ReplayContextHasFullHistory
    (ctx : ReplayContext) : Prop :=
  ReplayContextHasOrigins ctx ∧
  DeletionIdsInHistory ctx.applied ctx.merge

theorem emptyReplayContext_has_full_history :
    ReplayContextHasFullHistory emptyReplayContext := by
  exact ⟨emptyReplayContext_has_origins,
    empty_deletion_ids_in_history⟩

theorem replayOneEvent_preserves_full_history_if_ready
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hvalid :
      ReplayContextHasFullHistory ctx)
    (hready :
      ReplayInsertionReady graph ctx next)
    (hrun :
      replayOneEvent graph ctx next = some result) :
    ReplayContextHasFullHistory result := by

  constructor

  · exact replayOneEvent_preserves_origins_if_ready
      graph ctx result next
      hvalid.1 hready hrun

  · exact replayOneEvent_preserves_deletion_id_history
      graph ctx result next
      hvalid.2 hrun


/-!
# Full history invariant across successful replay prefixes

The replay fold starts with an empty state.

If the insertion-readiness condition is established
at each successful step, all three history properties
are preserved through the entire replay:

1. insertion-item provenance;
2. deletion-target validity;
3. deletion-ID provenance.

The remaining work is to prove insertion readiness
from scheduler freshness and prepare-count correctness.

No sorry declarations or new axioms.
-/

theorem replayPrefix_preserves_full_history_if_ready
    (graph events : EventGraph)
    (result : ReplayContext)
    (hready :
      ∀ (ctx nextCtx : ReplayContext) (next : Event),
        ReplayContextHasFullHistory ctx →
        replayOneEvent graph ctx next = some nextCtx →
        ReplayInsertionReady graph ctx next)
    (hrun :
      events.foldlM (replayOneEvent graph)
        emptyReplayContext = some result) :
    ReplayContextHasFullHistory result := by

  apply foldlM_preserves_property
    events
    (replayOneEvent graph)
    ReplayContextHasFullHistory
    (by
      intro ctx nextCtx next hctx hstep
      exact replayOneEvent_preserves_full_history_if_ready
        graph ctx nextCtx next
        hctx
        (hready ctx nextCtx next hctx hstep)
        hstep)
    emptyReplayContext result
    emptyReplayContext_has_full_history
    hrun

/--
Deletion-ID history alone is unconditional:
every successful replay prefix preserves it,
without any scheduler or count-correctness
assumptions.
-/
theorem replayPrefix_preserves_deletion_id_history
    (graph events : EventGraph)
    (result : ReplayContext)
    (hrun :
      events.foldlM (replayOneEvent graph)
        emptyReplayContext = some result) :
    DeletionIdsInHistory result.applied result.merge := by

  apply foldlM_preserves_property
    events
    (replayOneEvent graph)
    (fun ctx =>
      DeletionIdsInHistory ctx.applied ctx.merge)
    (by
      intro ctx nextCtx next hctx hstep
      exact replayOneEvent_preserves_deletion_id_history
        graph ctx nextCtx next hctx hstep)
    emptyReplayContext result
    empty_deletion_ids_in_history
    hrun

end EgWalker
