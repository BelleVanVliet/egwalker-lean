import EgWalker.Proofs.Replay.PrepareReconstruction
import EgWalker.Proofs.Replay.RecordAndReplayInvariants

/-!
# Replay validity: executable success witnesses and causal readiness

This module reasons about the *actual* partial replay engine. It deliberately
separates necessary properties of successful executions from the harder task
of proving that every semantically valid history executes successfully.

The latter needs stronger graph, prepare-state, and position invariants; it
cannot be established merely by unpacking `Option` results.
-/

namespace EgWalker

-- ============================================================
-- RV1: Exact characterization of a successful replay step
-- ============================================================

/-- The intermediate states that justify a successful replay step. -/
def ReplayStepWitness (graph : EventGraph) (ctx after : ReplayContext)
    (next : Event) : Prop :=
  ∃ prepared merged : MergeState,
    prepareForEvent ctx.merge graph ctx.applied
      ctx.prepareVersion next = some prepared ∧
    applyNewEvent prepared next = some merged ∧
    after = {
      merge := merged
      applied := ctx.applied ++ [next]
      prepareVersion := next.id :: parentVersionIds graph next
    }

/-- One step succeeds precisely when preparation and application both succeed. -/
theorem replayOneEvent_iff_witness
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event) :
    replayOneEvent graph ctx next = some after ↔
      ReplayStepWitness graph ctx after next := by
  constructor
  · intro hrun
    unfold replayOneEvent at hrun
    dsimp at hrun
    cases hprepare : prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next with
    | none =>
        simp [hprepare] at hrun
    | some prepared =>
        cases happly : applyNewEvent prepared next with
        | none =>
            simp [hprepare, happly] at hrun
        | some merged =>
            simp [hprepare, happly] at hrun
            exact ⟨prepared, merged, hprepare, happly, hrun.symm⟩
  · intro hwitness
    obtain ⟨prepared, merged, hprepare, happly, rfl⟩ := hwitness
    simp [replayOneEvent, hprepare, happly]

/-- A successful event appends exactly that event to the applied history. -/
theorem replayOneEvent_applied_exact
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    after.applied = ctx.applied ++ [next] := by
  obtain ⟨prepared, merged, hprepare, happly, hafter⟩ :=
    (replayOneEvent_iff_witness graph ctx after next).mp hrun
  rw [hafter]

/-- The next prepare version is the new event and all its causal ancestors. -/
theorem replayOneEvent_version_exact
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    after.prepareVersion = next.id :: parentVersionIds graph next := by
  obtain ⟨prepared, merged, hprepare, happly, hafter⟩ :=
    (replayOneEvent_iff_witness graph ctx after next).mp hrun
  rw [hafter]

/-- Every successful event has a successful prepare step and edit step. -/
theorem replayOneEvent_has_intermediate_states
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    ∃ prepared : MergeState,
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared ∧
      applyNewEvent prepared next = some after.merge := by
  obtain ⟨prepared, merged, hprepare, happly, hafter⟩ :=
    (replayOneEvent_iff_witness graph ctx after next).mp hrun
  refine ⟨prepared, hprepare, ?_⟩
  simpa [hafter] using happly

/-- Sufficient concrete witnesses for a successful next event. -/
theorem replayOneEvent_succeeds_of_preparation_and_application
    (graph : EventGraph) (ctx : ReplayContext) (next : Event)
    (prepared merged : MergeState)
    (hprepare : prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared)
    (happly : applyNewEvent prepared next = some merged) :
    ∃ after : ReplayContext, replayOneEvent graph ctx next = some after := by
  refine ⟨{
    merge := merged
    applied := ctx.applied ++ [next]
    prepareVersion := next.id :: parentVersionIds graph next
  }, ?_⟩
  simp [replayOneEvent, hprepare, happly]

-- ============================================================
-- RV2: Necessary causal readiness at every successful step
-- ============================================================

/-- The computed causal parent version must be available before the event. -/
theorem replayOneEvent_requires_available_parents
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    (parentVersionIds graph next).all
      (fun id => ctx.applied.any (fun previous => previous.id == id)) = true := by
  obtain ⟨prepared, hprepare, happly⟩ :=
    replayOneEvent_has_intermediate_states graph ctx after next hrun
  unfold prepareForEvent at hprepare
  by_cases havailable :
      (parentVersionIds graph next).all
        (fun id => ctx.applied.any
          (fun previous => previous.id == id)) = true
  · exact havailable
  · simp [havailable] at hprepare

/-- All previously applied events remain applied after a successful step. -/
theorem replayOneEvent_preserves_applied_membership
    (graph : EventGraph) (ctx after : ReplayContext) (next old : Event)
    (hrun : replayOneEvent graph ctx next = some after)
    (hold : old ∈ ctx.applied) :
    old ∈ after.applied := by
  rw [replayOneEvent_applied_exact graph ctx after next hrun]
  exact List.mem_append.mpr (Or.inl hold)

/-- The new event is part of the successful result's applied history. -/
theorem replayOneEvent_adds_event
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    next ∈ after.applied := by
  rw [replayOneEvent_applied_exact graph ctx after next hrun]
  exact List.mem_append.mpr (Or.inr (by simp))

/-- A successful step adds one event to the applied history length. -/
theorem replayOneEvent_applied_length
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    after.applied.length = ctx.applied.length + 1 := by
  rw [replayOneEvent_applied_exact graph ctx after next hrun]
  simp

-- ============================================================
-- RV3: What a successful prepare phase guarantees
-- ============================================================

/-- Temporary preparation preserves the effect text and unique insertion IDs. -/
theorem replayOneEvent_preparation_preserves_core
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hunique : UniqueMergeIds ctx.merge.items)
    (hrun : replayOneEvent graph ctx next = some after) :
    ∃ prepared : MergeState,
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared ∧
      applyNewEvent prepared next = some after.merge ∧
      effectText prepared.items = effectText ctx.merge.items ∧
      UniqueMergeIds prepared.items := by
  obtain ⟨prepared, hprepare, happly⟩ :=
    replayOneEvent_has_intermediate_states graph ctx after next hrun
  have hcore := prepareForEvent_correct_unique
    ctx.merge prepared graph ctx.applied ctx.prepareVersion next
    hunique hprepare
  exact ⟨prepared, hprepare, happly, hcore.1, hcore.2⟩

/-- Preparation cannot change the stable table of deletion targets. -/
theorem replayOneEvent_preparation_preserves_deletion_records
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hrun : replayOneEvent graph ctx next = some after) :
    ∃ prepared : MergeState,
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared ∧
      applyNewEvent prepared next = some after.merge ∧
      prepared.deletions = ctx.merge.deletions := by
  obtain ⟨prepared, hprepare, happly⟩ :=
    replayOneEvent_has_intermediate_states graph ctx after next hrun
  have hrecords := prepareForEvent_preserves_records
    ctx.merge prepared graph ctx.applied ctx.prepareVersion next hprepare
  exact ⟨prepared, hprepare, happly, hrecords⟩

-- ============================================================
-- RV4: Fold invariant for the complete applied-event history
-- ============================================================

/-- A successful fold applies exactly its input event sequence, in order. -/
theorem replayFold_applied_exact
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish) :
    finish.applied = start.applied ++ events := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      simp
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph start event with
      | none =>
          simp [hstep] at hrun
      | some middle =>
          have htail :
              rest.foldlM (replayOneEvent graph) middle = some finish := by
            simpa [hstep] using hrun
          calc
            finish.applied = middle.applied ++ rest := ih middle htail
            _ = (start.applied ++ [event]) ++ rest := by
              rw [replayOneEvent_applied_exact graph start middle event hstep]
            _ = start.applied ++ (event :: rest) := by
              simp [List.append_assoc]

/-- The full schedule adds exactly as many events as it executes. -/
theorem replayFold_applied_length
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish) :
    finish.applied.length = start.applied.length + events.length := by
  rw [replayFold_applied_exact graph events start finish hrun]
  simp

/-- Every scheduled event appears in the applied history on success. -/
theorem replayFold_contains_scheduled_event
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext) (event : Event)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish)
    (hmember : event ∈ events) :
    event ∈ finish.applied := by
  rw [replayFold_applied_exact graph events start finish hrun]
  exact List.mem_append.mpr (Or.inr hmember)

/-- No event can appear in the output history without coming from the
    starting history or from the input schedule. -/
theorem replayFold_no_extra_applied_events
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext) (event : Event)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish)
    (hmember : event ∈ finish.applied) :
    event ∈ start.applied ∨ event ∈ events := by
  rw [replayFold_applied_exact graph events start finish hrun] at hmember
  exact List.mem_append.mp hmember

-- ============================================================
-- RV5: Fold invariant for the final prepare-version field
-- ============================================================

/-- The prepare version after a schedule is the one assigned by its last
    successful event; for the empty schedule it remains unchanged. -/
def scheduledPrepareVersion (graph : EventGraph)
    (initial : List EventId) (events : EventGraph) : List EventId :=
  events.foldl (fun _ event => event.id :: parentVersionIds graph event)
    initial

/-- Successful replay has exactly the prepare-version history of its steps. -/
theorem replayFold_version_exact
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish) :
    finish.prepareVersion =
      scheduledPrepareVersion graph start.prepareVersion events := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      rfl
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph start event with
      | none =>
          simp [hstep] at hrun
      | some middle =>
          have htail :
              rest.foldlM (replayOneEvent graph) middle = some finish := by
            simpa [hstep] using hrun
          have hversion :=
            replayOneEvent_version_exact graph start middle event hstep
          change finish.prepareVersion =
            scheduledPrepareVersion graph
              (event.id :: parentVersionIds graph event) rest
          simpa [scheduledPrepareVersion, hversion] using
            (ih middle htail)

-- ============================================================
-- RV6: Every event of a successful trace has available ancestors
-- ============================================================

/-- A prefix-by-prefix certificate of causal availability for a schedule.
    This uses executable causal-closure IDs, not a new validity axiom. -/
def ParentsAvailableAlong (graph : EventGraph) :
    EventGraph → EventGraph → Prop
  | _, [] => True
  | applied, event :: rest =>
      (parentVersionIds graph event).all
        (fun id => applied.any (fun earlier => earlier.id == id)) = true ∧
      ParentsAvailableAlong graph (applied ++ [event]) rest

/-- Every successful replay fold certifies causal readiness at each step. -/
theorem replayFold_parents_available
    (graph : EventGraph) (events : EventGraph)
    (start finish : ReplayContext)
    (hrun : events.foldlM (replayOneEvent graph) start = some finish) :
    ParentsAvailableAlong graph start.applied events := by
  induction events generalizing start with
  | nil =>
      trivial
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph start event with
      | none =>
          simp [hstep] at hrun
      | some middle =>
          have htail :
              rest.foldlM (replayOneEvent graph) middle = some finish := by
            simpa [hstep] using hrun
          have hready :=
            replayOneEvent_requires_available_parents
              graph start middle event hstep
          have hrest : ParentsAvailableAlong graph middle.applied rest :=
            ih middle htail
          have hhistory :=
            replayOneEvent_applied_exact graph start middle event hstep
          change
            (parentVersionIds graph event).all
              (fun id => start.applied.any
                (fun earlier => earlier.id == id)) = true ∧
            ParentsAvailableAlong graph (start.applied ++ [event]) rest
          constructor
          · exact hready
          · simpa [hhistory] using hrest

/-- If a nonempty schedule successfully replays from an empty applied
    history, its first event has an empty causal parent version. -/
theorem successful_first_event_has_empty_parent_version
    (graph : EventGraph) (first : Event) (rest : EventGraph)
    (finish : ReplayContext)
    (hrun : (first :: rest).foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    parentVersionIds graph first = [] := by
  have hready := replayFold_parents_available
    graph (first :: rest) emptyReplayContext finish hrun
  have hfirst :
      (parentVersionIds graph first).all
        (fun id => ([] : EventGraph).any
          (fun earlier => earlier.id == id)) = true := by
    exact hready.1
  have hnone :
      (parentVersionIds graph first).all (fun _ => false) = true := by
    simpa [emptyReplayContext] using hfirst
  cases hparents : parentVersionIds graph first with
  | nil => rfl
  | cons parent parents =>
      simp [hparents] at hnone

-- ============================================================
-- RV7: State replay implies a genuine successful schedule trace
-- ============================================================

/-- A successful final replay has an actual topological scheduler result,
    an actual successful fold, and the exact resulting merge state. -/
theorem replayEgWalkerState_has_execution
    (graph : EventGraph) (state : MergeState)
    (hreplay : replayEgWalkerState graph = some state) :
    ∃ schedule : EventGraph, ∃ result : ReplayContext,
      topologicalEvents graph = some schedule ∧
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some result ∧
      result.merge = state ∧
      result.applied = schedule ∧
      ParentsAvailableAlong graph [] schedule := by
  unfold replayEgWalkerState at hreplay
  cases hsched : topologicalEvents graph with
  | none =>
      simp [hsched] at hreplay
  | some schedule =>
      cases hrun :
          schedule.foldlM (replayOneEvent graph)
            emptyReplayContext with
      | none =>
          simp [hsched, hrun] at hreplay
      | some result =>
          have hmerge : result.merge = state := by
            simpa [hsched, hrun] using hreplay
          have happlied : result.applied = schedule := by
            have heq := replayFold_applied_exact
              graph schedule emptyReplayContext result hrun
            simpa [emptyReplayContext] using heq
          have hready := replayFold_parents_available
            graph schedule emptyReplayContext result hrun
          exact ⟨schedule, result, rfl, hrun,
            hmerge, happlied, hready⟩

/-- Conversely, an actual successful schedule and fold produce state replay. -/
theorem replayEgWalkerState_of_execution
    (graph : EventGraph) (state : MergeState)
    (schedule : EventGraph) (result : ReplayContext)
    (hsched : topologicalEvents graph = some schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some result)
    (hmerge : result.merge = state) :
    replayEgWalkerState graph = some state := by
  simp [replayEgWalkerState, hsched, hrun, hmerge]

/-- A complete execution characterization, without assuming validity. -/
theorem replayEgWalkerState_success_iff
    (graph : EventGraph) (state : MergeState) :
    replayEgWalkerState graph = some state ↔
      ∃ schedule : EventGraph, ∃ result : ReplayContext,
        topologicalEvents graph = some schedule ∧
        schedule.foldlM (replayOneEvent graph)
          emptyReplayContext = some result ∧
        result.merge = state := by
  constructor
  · intro h
    obtain ⟨schedule, result, hsched, hrun, hmerge, _, _⟩ :=
      replayEgWalkerState_has_execution graph state h
    exact ⟨schedule, result, hsched, hrun, hmerge⟩
  · rintro ⟨schedule, result, hsched, hrun, hmerge⟩
    exact replayEgWalkerState_of_execution
      graph state schedule result hsched hrun hmerge

-- ============================================================
-- RV8: Connection to the real identity-tagged replay interface
-- ============================================================

/-- Every successful tagged replay is generated by a successful state run. -/
theorem replayEgWalkerTagged_has_execution
    (graph : EventGraph) (doc : TaggedDocument)
    (hreplay : replayEgWalkerTagged graph = some doc) :
    ∃ schedule : EventGraph, ∃ result : ReplayContext,
      topologicalEvents graph = some schedule ∧
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some result ∧
      result.applied = schedule ∧
      ParentsAvailableAlong graph [] schedule ∧
      effectTaggedDocument result.merge.items = doc := by
  cases hstate : replayEgWalkerState graph with
  | none =>
      simp [replayEgWalkerTagged, hstate] at hreplay
  | some state =>
      have hdoc : effectTaggedDocument state.items = doc := by
        simpa [replayEgWalkerTagged, hstate] using hreplay
      obtain ⟨schedule, result, hsched, hrun,
        hmerge, happlied, hready⟩ :=
        replayEgWalkerState_has_execution graph state hstate
      refine ⟨schedule, result, hsched, hrun,
        happlied, hready, ?_⟩
      simpa [hmerge] using hdoc

/-- A successful state replay produces exactly the corresponding tagged
    document, rather than an unrelated abstract replay result. -/
theorem replayEgWalkerTagged_of_execution
    (graph : EventGraph)
    (schedule : EventGraph) (result : ReplayContext)
    (hsched : topologicalEvents graph = some schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some result) :
    replayEgWalkerTagged graph =
      some (effectTaggedDocument result.merge.items) := by
  simp [replayEgWalkerTagged, replayEgWalkerState, hsched, hrun]

-- ============================================================
-- RV9: The precise next semantic proof obligation
-- ============================================================

/-- Under explicitly stated (still outstanding) local reconstruction
    obligations, a successful step really applies its edit in the
    parent's causal prepare version. This lemma connects the executable
    step to `PrepareStateMatchesVersion`, rather than merely extracting
    an `Option` witness. -/
theorem replayOneEvent_prepares_correct_parent_version
    (graph : EventGraph) (ctx after : ReplayContext) (next : Event)
    (hmatch : PrepareStateMatchesVersion
      ctx.merge ctx.prepareVersion)
    (hretreat :
      ∀ (s t : MergeState) (event : Event)
        (version : List EventId),
        PrepareStateMatchesVersion s version →
        retreatAppliedEvent s event = some t →
        PrepareStateMatchesVersion t
          (retreatVersionStep version event))
    (hadvance :
      ∀ (s t : MergeState) (event : Event)
        (version : List EventId),
        PrepareStateMatchesVersion s version →
        advanceAppliedEvent s event = some t →
        PrepareStateMatchesVersion t
          (advanceVersionStep version event))
    (hschedule :
      SameVersionMembers
        ((eventsToAdvance ctx.applied
          ctx.prepareVersion
          (parentVersionIds graph next)).foldl
            advanceVersionStep
          ((eventsToRetreat ctx.applied
            ctx.prepareVersion
            (parentVersionIds graph next)).foldl
              retreatVersionStep ctx.prepareVersion))
        (parentVersionIds graph next))
    (hrun : replayOneEvent graph ctx next = some after) :
    ∃ prepared : MergeState,
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared ∧
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph next) ∧
      applyNewEvent prepared next = some after.merge := by
  obtain ⟨prepared, hprepare, happly⟩ :=
    replayOneEvent_has_intermediate_states graph ctx after next hrun
  have hprepared := prepareForEvent_matches_parents
    ctx.merge prepared graph ctx.applied ctx.prepareVersion next
    hmatch hretreat hadvance hschedule hprepare
  exact ⟨prepared, hprepare, hprepared, happly⟩

-- ============================================================
-- RV10: Executable sanity checks, with proofs rather than #eval
-- ============================================================

/-- Empty input has an empty successful tagged replay. -/
theorem replay_empty_graph_success :
    replayEgWalkerTagged [] = some [] := by
  decide

/-- A structurally schedulable graph can still fail because an edit
    index is invalid; graph structure alone is not replay validity. -/
theorem replay_invalid_index_rejected :
    replayEgWalkerTagged invalidIndexExample = none := by
  decide

/-- The causal scheduler rejects a history with missing dependencies. -/
theorem replay_missing_parent_rejected :
    replayEgWalkerTagged missingParentExample = none := by
  decide

/-- The causal scheduler rejects a two-event dependency cycle. -/
theorem replay_cyclic_graph_rejected :
    replayEgWalkerTagged cyclicExample = none := by
  decide

end EgWalker
