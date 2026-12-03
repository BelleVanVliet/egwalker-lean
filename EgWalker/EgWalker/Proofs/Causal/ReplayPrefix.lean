import EgWalker.Proofs.Causal.PrepareAvailability
import EgWalker.Proofs.Causal.ReplayWitness

/-!
# Replay-prefix invariants for the executable Eg-walker interpreter

A successful replay is a sequence of successful calls to `replayOneEvent`.
This module identifies the interpreter context at *every* prefix of that
sequence and connects it to the causal scheduler and prepare availability.

The statements concern the real `foldlM` interpreter, not an abstract replay
placeholder. They do not assume that every structurally valid graph replays
successfully (that is proved later: `prepare_succeeds`,
`egWalkerReplay_valid_iff_succeeds`).

Related modules: `Causal/PrepareAvailability` (the causal prepare version is
available at every scheduled event) and `Causal/PrepareCountLaws`
(version-indexed prepare invariants along the replay).
-/

namespace EgWalker

-- ============================================================
-- RP1. A successful fold can be split at any prefix
-- ============================================================

/-- If the whole event sequence succeeds, processing any initial segment
    succeeds as well, and the remainder continues from that intermediate
    context. -/
theorem replayFold_split_success
    (graph before after : EventGraph)
    (start finish : ReplayContext)
    (hrun : (before ++ after).foldlM (replayOneEvent graph) start =
      some finish) :
    ∃ middle : ReplayContext,
      before.foldlM (replayOneEvent graph) start = some middle ∧
      after.foldlM (replayOneEvent graph) middle = some finish := by
  induction before generalizing start with
  | nil =>
      refine ⟨start, rfl, ?_⟩
      simpa using hrun
  | cons event rest ih =>
      simp only [List.cons_append, List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph start event with
      | none =>
          simp [hstep] at hrun
      | some intermediate =>
          have htail :
              (rest ++ after).foldlM (replayOneEvent graph)
                intermediate = some finish := by
            simpa [hstep] using hrun
          obtain ⟨middle, hrest, hafter⟩ :=
            ih intermediate htail
          refine ⟨middle, ?_, hafter⟩
          simp only [List.foldlM_cons]
          simpa [hstep] using hrest

-- ============================================================
-- RP2. The replay context faithfully records the executed prefix
-- ============================================================

/-- The two bookkeeping fields that the replay engine must update exactly.
    This is intentionally distinct from the *semantic* prepare-count
    invariant, which we still need to establish. -/
def ReplayPrefixShape
    (graph before : EventGraph) (ctx : ReplayContext) : Prop :=
  ctx.applied = before ∧
  ctx.prepareVersion = scheduledPrepareVersion graph [] before

/-- Every successful execution of a prefix from the empty context has
    precisely that prefix as its applied event history, and has the
    prepare-version field determined by its final event. -/
theorem replayFold_prefix_shape
    (graph before : EventGraph) (ctx : ReplayContext)
    (hrun : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx) :
    ReplayPrefixShape graph before ctx := by
  constructor
  · have happ := replayFold_applied_exact
      graph before emptyReplayContext ctx hrun
    simpa [ReplayPrefixShape, emptyReplayContext] using happ
  · have hversion := replayFold_version_exact
      graph before emptyReplayContext ctx hrun
    simpa [emptyReplayContext] using hversion

/-- Any prefix of an entirely successful execution has an actual
    intermediate context satisfying both bookkeeping invariants. -/
theorem replayFold_every_prefix_shape
    (graph before after : EventGraph)
    (finish : ReplayContext)
    (hrun : (before ++ after).foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    ∃ ctx : ReplayContext,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      ReplayPrefixShape graph before ctx ∧
      after.foldlM (replayOneEvent graph) ctx = some finish := by
  obtain ⟨ctx, hbefore, hafter⟩ :=
    replayFold_split_success graph before after
      emptyReplayContext finish hrun
  exact ⟨ctx, hbefore,
    replayFold_prefix_shape graph before ctx hbefore, hafter⟩

-- ============================================================
-- RP3. Recover the precise transition at any point in a run
-- ============================================================

/-- A complete successful replay certifies the actual transition across
    any selected event, not merely the final state of the fold. -/
theorem replayFold_event_at_position
    (graph before after : EventGraph) (event : Event)
    (finish : ReplayContext)
    (hrun : (before ++ event :: after).foldlM
      (replayOneEvent graph) emptyReplayContext = some finish) :
    ∃ ctx nextCtx : ReplayContext,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      ReplayPrefixShape graph before ctx ∧
      replayOneEvent graph ctx event = some nextCtx ∧
      nextCtx.applied = before ++ [event] ∧
      nextCtx.prepareVersion = event.id :: parentVersionIds graph event ∧
      after.foldlM (replayOneEvent graph) nextCtx = some finish := by
  obtain ⟨ctx, hbefore, htail⟩ :=
    replayFold_split_success graph before (event :: after)
      emptyReplayContext finish hrun
  have hshape := replayFold_prefix_shape graph before ctx hbefore
  simp only [List.foldlM_cons] at htail
  cases hstep : replayOneEvent graph ctx event with
  | none =>
      simp [hstep] at htail
  | some nextCtx =>
      have hafter :
          after.foldlM (replayOneEvent graph) nextCtx = some finish := by
        simpa [hstep] using htail
      have happ := replayOneEvent_applied_exact
        graph ctx nextCtx event hstep
      have hversion := replayOneEvent_version_exact
        graph ctx nextCtx event hstep
      refine ⟨ctx, nextCtx, hbefore, hshape, hstep, ?_, hversion, hafter⟩
      rw [happ, hshape.1]

/-- Every event encountered during a successful replay has concrete
    intermediate states proving both prepare and edit application succeeded. -/
theorem replayFold_event_prepared_at_position
    (graph before after : EventGraph) (event : Event)
    (finish : ReplayContext)
    (hrun : (before ++ event :: after).foldlM
      (replayOneEvent graph) emptyReplayContext = some finish) :
    ∃ ctx nextCtx : ReplayContext, ∃ prepared : MergeState,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      ReplayPrefixShape graph before ctx ∧
      prepareForEvent ctx.merge graph before ctx.prepareVersion event =
        some prepared ∧
      applyNewEvent prepared event = some nextCtx.merge ∧
      nextCtx.applied = before ++ [event] ∧
      nextCtx.prepareVersion = event.id :: parentVersionIds graph event ∧
      after.foldlM (replayOneEvent graph) nextCtx = some finish := by
  obtain ⟨ctx, nextCtx, hbefore, hshape, hstep,
    happ, hversion, hafter⟩ :=
    replayFold_event_at_position graph before after event finish hrun
  obtain ⟨prepared, hprepare, happly⟩ :=
    replayOneEvent_has_intermediate_states
      graph ctx nextCtx event hstep
  refine ⟨ctx, nextCtx, prepared,
    hbefore, hshape, ?_, happly, happ, hversion, hafter⟩
  rw [hshape.1] at hprepare
  exact hprepare

-- ============================================================
-- RP4. A successful scheduled prefix is causally closed
-- ============================================================

/-- At any successful scheduled prefix, the interpreter's `applied`
    field is parent-closed both as an event list and as IDs referring
    back to the original input graph. -/
theorem scheduledReplay_prefix_causal_closed
    (graph schedule before after : EventGraph)
    (ctx : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ after)
    (hrun : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx) :
    ParentClosedPrefix ctx.applied ∧
    GraphClosedIds graph (ctx.applied.map Event.id) := by
  have hshape := replayFold_prefix_shape graph before ctx hrun
  rw [hshape.1]
  exact ⟨
    topologicalEvents_prefix_parent_closed
      graph schedule before after hschedule hsplit,
    topologicalEvents_prefix_graph_closed
      graph schedule before after hvalid hschedule hsplit⟩

/-- The actual replay context at a scheduled event has all IDs in the
    computed parent version available, without relying on the success
    of the preparation step for that conclusion. -/
theorem scheduledReplay_context_parent_version_available
    (graph schedule before after : EventGraph)
    (event : Event) (ctx : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after)
    (hrun : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx) :
    (parentVersionIds graph event).all
      (fun id => ctx.applied.any
        (fun earlier => earlier.id == id)) = true := by
  have hshape := replayFold_prefix_shape graph before ctx hrun
  rw [hshape.1]
  exact topologicalEvents_parentVersion_available
    graph schedule before after event hvalid hschedule hsplit

/-- The next event is scheduler-ready against the interpreter's real
    applied-history field, not merely against an abstract prefix. -/
theorem scheduledReplay_context_next_ready
    (graph schedule before after : EventGraph)
    (event : Event) (ctx : ReplayContext)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after)
    (hrun : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx) :
    readyAfter ctx.applied event = true := by
  have hshape := replayFold_prefix_shape graph before ctx hrun
  rw [hshape.1]
  exact topologicalEvents_ready_at_prefix
    graph schedule before after event hschedule hsplit

-- ============================================================
-- RP5. Actual scheduled steps reduce to the version transition
-- ============================================================

/-- On a structurally valid graph, a successfully executed scheduled event
    is necessarily backed by a successful unguarded `changePrepareVersion`
    followed by a successful edit application. -/
theorem successfulScheduledReplay_event_change_and_apply
    (graph schedule before after : EventGraph) (event : Event)
    (finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    ∃ ctx nextCtx : ReplayContext, ∃ prepared : MergeState,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      ReplayPrefixShape graph before ctx ∧
      changePrepareVersion ctx.merge before ctx.prepareVersion
        (parentVersionIds graph event) = some prepared ∧
      applyNewEvent prepared event = some nextCtx.merge ∧
      nextCtx.applied = before ++ [event] ∧
      nextCtx.prepareVersion = event.id :: parentVersionIds graph event ∧
      after.foldlM (replayOneEvent graph) nextCtx = some finish := by
  have hsplitRun :
      (before ++ event :: after).foldlM (replayOneEvent graph)
        emptyReplayContext = some finish := by
    simpa only [hsplit] using hrun
  obtain ⟨ctx, nextCtx, prepared,
    hbefore, hshape, hprepare, happly, happ, hversion, hafter⟩ :=
    replayFold_event_prepared_at_position
      graph before after event finish hsplitRun
  have hguard := prepareForScheduledEvent_eq_change
    graph schedule before after event ctx.merge ctx.prepareVersion
    hvalid hschedule hsplit
  have hchange :
      changePrepareVersion ctx.merge before ctx.prepareVersion
        (parentVersionIds graph event) = some prepared := by
    rw [← hguard]
    exact hprepare
  exact ⟨ctx, nextCtx, prepared,
    hbefore, hshape, hchange, happly, happ, hversion, hafter⟩

-- ============================================================
-- RP6. Package the prefix theorem for the public replay interface
-- ============================================================

/-- Every successful state replay comes from an actual complete schedule,
    and at *every event position* its prepare-version transition and edit
    application succeeded with an exact applied-history prefix. -/
theorem replayEgWalkerState_all_prefixes_certified
    (graph : EventGraph) (state : MergeState)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerState graph = some state) :
    ∃ schedule : EventGraph, ∃ finish : ReplayContext,
      topologicalEvents graph = some schedule ∧
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some finish ∧
      finish.merge = state ∧
      (∀ before after : EventGraph, ∀ event : Event,
        schedule = before ++ event :: after →
        ∃ ctx nextCtx : ReplayContext, ∃ prepared : MergeState,
          before.foldlM (replayOneEvent graph)
            emptyReplayContext = some ctx ∧
          ReplayPrefixShape graph before ctx ∧
          changePrepareVersion ctx.merge before ctx.prepareVersion
            (parentVersionIds graph event) = some prepared ∧
          applyNewEvent prepared event = some nextCtx.merge ∧
          nextCtx.applied = before ++ [event] ∧
          nextCtx.prepareVersion = event.id :: parentVersionIds graph event ∧
          after.foldlM (replayOneEvent graph) nextCtx = some finish) := by
  obtain ⟨schedule, finish, hschedule, hrun, hmerge, _, _⟩ :=
    replayEgWalkerState_has_execution graph state hreplay
  refine ⟨schedule, finish, hschedule, hrun, hmerge, ?_⟩
  intro before after event hsplit
  exact successfulScheduledReplay_event_change_and_apply
    graph schedule before after event finish
    hvalid hschedule hsplit hrun

end EgWalker
