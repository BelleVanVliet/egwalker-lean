import EgWalker.Proofs.Causal.ReplayPrefix

/-!
# Version-indexed prepare invariants along executable replay

The previously proved prefix theorem identifies the interpreter's bookkeeping
fields. This module lifts *local* prepare-count preservation obligations to
an invariant at every prefix of the actual `foldlM` replay engine.

The two local laws below are intentionally explicit: they are the outstanding
semantic proof obligations, not new axioms or assertions that they hold.
No `sorry` is used in this module.
-/

namespace EgWalker

-- ============================================================
-- PI1. The interpreter's semantic prepare invariant
-- ============================================================

/-- Prepare counts agree with the version actually stored by the interpreter. -/
def ReplayPrepareInvariant (ctx : ReplayContext) : Prop :=
  PrepareStateMatchesVersion ctx.merge ctx.prepareVersion

/-- The real initial interpreter context satisfies the semantic invariant. -/
theorem emptyReplayContext_prepare_invariant :
    ReplayPrepareInvariant emptyReplayContext := by
  simpa [ReplayPrepareInvariant, emptyReplayContext] using
    empty_prepare_state_matches_version

-- ============================================================
-- PI2. The two remaining *local* semantic proof obligations
-- ============================================================

/-- The version change in a scheduled execution reconstructs the requested
    prepare counts. The scheduler and actual prior applied history are fixed.

    Proving this predicate requires the retreat/advance count-update lemmas
    and version-membership reconstruction; it is NOT assumed globally. -/
def ScheduledPrepareCountLaw (graph schedule : EventGraph) : Prop :=
  ∀ before after event (ctx : ReplayContext) (prepared : MergeState),
    schedule = before ++ event :: after →
    ctx.applied = before →
    PrepareStateMatchesVersion ctx.merge ctx.prepareVersion →
    changePrepareVersion ctx.merge before ctx.prepareVersion
      (parentVersionIds graph event) = some prepared →
    PrepareStateMatchesVersion prepared (parentVersionIds graph event)

/-- Applying a new edit to its correct causal prepare version produces the
    counts for the version including that edit. This is the remaining
    insertion/deletion semantics obligation, not an assertion of validity. -/
def ScheduledApplyCountLaw (graph schedule : EventGraph) : Prop :=
  ∀ before after event (prepared merged : MergeState),
    schedule = before ++ event :: after →
    PrepareStateMatchesVersion prepared (parentVersionIds graph event) →
    applyNewEvent prepared event = some merged →
    PrepareStateMatchesVersion merged
      (event.id :: parentVersionIds graph event)

-- ============================================================
-- PI3. A real scheduled replay segment preserves the invariant
-- ============================================================

/-- A segment of the executable fold transports the prepare-count invariant.
    `done` and `future` identify this segment's position in the full schedule. -/
private theorem scheduledReplay_segment_matches
    (graph schedule done segment future : EventGraph)
    (ctx finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepare : ScheduledPrepareCountLaw graph schedule)
    (happly : ScheduledApplyCountLaw graph schedule)
    (hposition : schedule = (done ++ segment) ++ future)
    (happlied : ctx.applied = done)
    (hmatch : ReplayPrepareInvariant ctx)
    (hrun : segment.foldlM (replayOneEvent graph) ctx = some finish) :
    ReplayPrepareInvariant finish := by
  induction segment generalizing done ctx with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hmatch
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph ctx event with
      | none =>
          simp [hstep] at hrun
      | some nextCtx =>
          have hremaining :
              rest.foldlM (replayOneEvent graph) nextCtx = some finish := by
            simpa [hstep] using hrun
          have hsplit : schedule = done ++ event :: (rest ++ future) := by
            simpa [List.append_assoc] using hposition
          obtain ⟨prepared, hpreparedStep, happliedStep⟩ :=
            replayOneEvent_has_intermediate_states graph ctx nextCtx event hstep
          have hpreparedAtDone :
              prepareForEvent ctx.merge graph done ctx.prepareVersion event =
                some prepared := by
            simpa [happlied] using hpreparedStep
          have hchange :
              changePrepareVersion ctx.merge done ctx.prepareVersion
                (parentVersionIds graph event) = some prepared := by
            rw [← prepareForScheduledEvent_eq_change
              graph schedule done (rest ++ future) event
              ctx.merge ctx.prepareVersion hvalid hschedule hsplit]
            exact hpreparedAtDone
          have hpreparedCounts :
              PrepareStateMatchesVersion prepared
                (parentVersionIds graph event) :=
            hprepare done (rest ++ future) event ctx prepared
              hsplit happlied hmatch hchange
          have hmergedCounts :
              PrepareStateMatchesVersion nextCtx.merge
                (event.id :: parentVersionIds graph event) :=
            happly done (rest ++ future) event prepared nextCtx.merge
              hsplit hpreparedCounts happliedStep
          have hnextMatch : ReplayPrepareInvariant nextCtx := by
            unfold ReplayPrepareInvariant
            rw [replayOneEvent_version_exact graph ctx nextCtx event hstep]
            exact hmergedCounts
          have hnextApplied : nextCtx.applied = done ++ [event] := by
            rw [replayOneEvent_applied_exact graph ctx nextCtx event hstep,
              happlied]
          have hnextPosition :
              schedule = ((done ++ [event]) ++ rest) ++ future := by
            simpa [List.append_assoc] using hposition
          exact ih (done ++ [event]) nextCtx
            hnextPosition hnextApplied hnextMatch hremaining

-- ============================================================
-- PI4. Every prefix of successful replay has correct prepare counts
-- ============================================================

/-- Under the two local count laws, *every* intermediate context of a
    successful scheduled execution satisfies the semantic prepare invariant.
    This is a theorem about actual replay, not the opaque `egWalkerReplay`. -/
theorem scheduledReplay_every_prefix_prepare_correct
    (graph schedule : EventGraph) (finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepare : ScheduledPrepareCountLaw graph schedule)
    (happly : ScheduledApplyCountLaw graph schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some finish)
    (before after : EventGraph)
    (hsplit : schedule = before ++ after) :
    ∃ ctx : ReplayContext,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      ReplayPrefixShape graph before ctx ∧
      ReplayPrepareInvariant ctx ∧
      after.foldlM (replayOneEvent graph) ctx = some finish := by
  have hwhole :
      (before ++ after).foldlM (replayOneEvent graph)
        emptyReplayContext = some finish := by
    simpa only [hsplit] using hrun
  obtain ⟨ctx, hbefore, hshape, hafter⟩ :=
    replayFold_every_prefix_shape graph before after finish hwhole
  have hposition : schedule = (([] ++ before) ++ after) := by
    simpa using hsplit
  have hmatch := scheduledReplay_segment_matches
    graph schedule [] before after emptyReplayContext ctx
    hvalid hschedule hprepare happly hposition rfl
    emptyReplayContext_prepare_invariant hbefore
  exact ⟨ctx, hbefore, hshape, hmatch, hafter⟩

-- ============================================================
-- PI5. The final interpreter state, and public successful replay
-- ============================================================

/-- A successful complete fold ends with the correct prepare counts under
    the same local laws. -/
theorem scheduledReplay_final_prepare_correct
    (graph schedule : EventGraph) (finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepare : ScheduledPrepareCountLaw graph schedule)
    (happly : ScheduledApplyCountLaw graph schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    ReplayPrepareInvariant finish := by
  apply scheduledReplay_segment_matches
    graph schedule [] schedule [] emptyReplayContext finish
    hvalid hschedule hprepare happly
  · simp
  · rfl
  · exact emptyReplayContext_prepare_invariant
  · exact hrun

/-- Connect the semantic prepare invariant to the *public* executable replay
    result. The hypotheses name precisely the two local semantic results
    still needed for every successful schedule. -/
theorem replayEgWalkerState_prepare_correct_of_local_laws
    (graph : EventGraph) (state : MergeState)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerState graph = some state)
    (hlaws : ∀ schedule,
      topologicalEvents graph = some schedule →
      ScheduledPrepareCountLaw graph schedule ∧
      ScheduledApplyCountLaw graph schedule) :
    ∃ schedule : EventGraph, ∃ finish : ReplayContext,
      topologicalEvents graph = some schedule ∧
      finish.merge = state ∧
      PrepareStateMatchesVersion state finish.prepareVersion := by
  obtain ⟨schedule, finish, hschedule, hrun, hmerge, _, _⟩ :=
    replayEgWalkerState_has_execution graph state hreplay
  obtain ⟨hprepare, happly⟩ := hlaws schedule hschedule
  have hfinal := scheduledReplay_final_prepare_correct
    graph schedule finish hvalid hschedule hprepare happly hrun
  refine ⟨schedule, finish, hschedule, hmerge, ?_⟩
  rw [← hmerge]
  exact hfinal

-- ============================================================
-- PI6. Relate the local prepare-count law to AU-AV assumptions
-- ============================================================

/-- Existing AU-AV reconstruction results can discharge the prepare-count
    obligation once the local retreat/advance laws and the version-membership
    schedule theorem are supplied. Unlike the earlier general theorem, this
    statement is specialized to real scheduled prefixes and real contexts. -/
theorem scheduledPrepareCountLaw_of_reconstruction
    (graph schedule : EventGraph)
    (hretreat :
      ∀ (s t : MergeState) (event : Event) (version : List EventId),
        PrepareStateMatchesVersion s version →
        retreatAppliedEvent s event = some t →
        PrepareStateMatchesVersion t (retreatVersionStep version event))
    (hadvance :
      ∀ (s t : MergeState) (event : Event) (version : List EventId),
        PrepareStateMatchesVersion s version →
        advanceAppliedEvent s event = some t →
        PrepareStateMatchesVersion t (advanceVersionStep version event))
    (hversion :
      ∀ before after event (ctx : ReplayContext),
        schedule = before ++ event :: after →
        ctx.applied = before →
        SameVersionMembers
          ((eventsToAdvance before ctx.prepareVersion
              (parentVersionIds graph event)).foldl advanceVersionStep
            ((eventsToRetreat before ctx.prepareVersion
                (parentVersionIds graph event)).foldl retreatVersionStep
              ctx.prepareVersion))
          (parentVersionIds graph event)) :
    ScheduledPrepareCountLaw graph schedule := by
  intro before after event ctx prepared hsplit happlied hmatch hchange
  exact changePrepareVersion_matches_target
    ctx.merge prepared before ctx.prepareVersion
    (parentVersionIds graph event)
    hmatch hretreat hadvance
    (hversion before after event ctx hsplit happlied) hchange

-- ============================================================
-- PI7. An unconditional no-op version transition lemma
-- ============================================================

/-- When the requested causal version is the version already represented by
    the context, no retreat or advance is required. In this case, the
    prepare-count invariant follows *without* either local count law. -/
theorem same_version_change_preserves_prepare_invariant
    (graph before : EventGraph) (event : Event)
    (ctx : ReplayContext) (prepared : MergeState)
    (hmatch : ReplayPrepareInvariant ctx)
    (hsame : parentVersionIds graph event = ctx.prepareVersion)
    (hchange : changePrepareVersion ctx.merge before ctx.prepareVersion
      (parentVersionIds graph event) = some prepared) :
    PrepareStateMatchesVersion prepared
      (parentVersionIds graph event) := by
  rw [hsame] at hchange
  have hnoop :=
    changePrepareVersion_same_version ctx.merge before ctx.prepareVersion
  rw [hnoop] at hchange
  cases hchange
  simpa [ReplayPrepareInvariant, hsame] using hmatch

/-- The same no-op fact for actual *scheduled* event preparation. The
    scheduler proof discharges the parent-availability check automatically. -/
theorem scheduled_same_version_preparation_matches
    (graph schedule before after : EventGraph) (event : Event)
    (ctx : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after)
    (happlied : ctx.applied = before)
    (hmatch : ReplayPrepareInvariant ctx)
    (hsame : parentVersionIds graph event = ctx.prepareVersion) :
    prepareForEvent ctx.merge graph ctx.applied ctx.prepareVersion event =
      some ctx.merge ∧
    PrepareStateMatchesVersion ctx.merge
      (parentVersionIds graph event) := by
  have hprepare := prepareForScheduledEvent_same_version
    graph schedule before after event ctx.merge ctx.prepareVersion
    hvalid hschedule hsplit hsame
  constructor
  · simpa [happlied] using hprepare
  · simpa [ReplayPrepareInvariant, hsame] using hmatch

end EgWalker
