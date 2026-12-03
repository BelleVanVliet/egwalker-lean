import EgWalker.Proofs.Replay.ExecutableReplayBridge

/-!
# Replay laws restricted to valid internal histories

The original `ScheduledApplyCountLaw` quantifies over arbitrary internal states,
including impossible deletion logs. That law is too strong: a malformed log can
already name a future insertion ID even when no item has been allocated.

This module exhibits the counterexample, proves the actual insertion case from
existing reachable-state invariants, and transports those facts through the
executable replay fold. The changed-version preparation law and the reachable
new-deletion count law remain explicit proof obligations.
-/
namespace EgWalker

/-! ## Concrete counterexample to the unrestricted apply law -/

private def auditId : EventId := { replica := 91, seq := 0 }
private def auditEvent : Event :=
  { id := auditId, parents := [], op := .insert 0 'A' }
private def auditItem : MergeItem :=
  { id := auditId, value := 'A', prepareCount := 1,
    effectVisible := true }
private def auditPhantomDeletion : RecordedDeletion :=
  { deletionId := auditId, targetId := auditId }
private def auditBefore : MergeState :=
  { items := [], deletions := [auditPhantomDeletion] }
private def auditAfter : MergeState :=
  { items := [auditItem], deletions := [auditPhantomDeletion] }

/-- The unrestricted apply-count law fails even for a one-insertion schedule.
    Its assumptions do not exclude phantom deletion records. -/
theorem scheduled_apply_count_law_not_unconditionally_true :
    ¬ ScheduledApplyCountLaw [auditEvent] [auditEvent] := by
  intro hclaimed
  have hbefore : PrepareStateMatchesVersion auditBefore [] := by
    intro item hitem
    simp [auditBefore] at hitem
  have hrun : applyNewEvent auditBefore auditEvent = some auditAfter := by
    rfl
  have hafter : PrepareStateMatchesVersion auditAfter [auditEvent.id] :=
    hclaimed [] [] auditEvent auditBefore auditAfter (by simp)
      hbefore hrun
  have hitem : auditItem ∈ auditAfter.items := by
    simp [auditAfter]
  have hfalse :
      auditItem.prepareCount ≠
        expectedPrepareCount auditAfter [auditEvent.id] auditItem := by
    decide
  exact hfalse (hafter auditItem hitem)

/-! ## The insertion case is provable on reachable, valid histories -/

/-- Unlike the unrestricted law, the insertion count equation follows
    directly from the validated insertion provenance, allocated deletion
    targets, deletion-ID history, and freshness of the next event. -/
theorem fresh_insertion_application_preserves_prepare_counts
    (applied : EventGraph) (before after : MergeState)
    (version : List EventId) (next : Event)
    (index : Nat) (value : Char)
    (horigins : InsertionItemProvenance applied before)
    (htargets : DeletionTargetsAllocated before)
    (hhistory : DeletionIdsInHistory applied before)
    (hfresh : ∀ prior, prior ∈ applied → prior.id ≠ next.id)
    (hcount : PrepareStateMatchesVersion before version)
    (hop : next.op = .insert index value)
    (hrun : applyNewEvent before next = some after) :
    PrepareStateMatchesVersion after (next.id :: version) := by
  have hdelFresh := deletion_ids_in_history_exclude_fresh
    applied before next hhistory hfresh
  have htargetFresh := valid_deletion_targets_exclude_fresh_id
    applied before next htargets horigins hfresh
  have hinsertion :
      applyNewInsertion before next.id index value = some after := by
    simpa [applyNewEvent, hop] using hrun
  exact (applyNewInsertion_preserves_invariants
    applied before after version next.id next.parents index value
    horigins hcount hfresh hdelFresh htargetFresh hinsertion).2

/-! ## Preparation is also stated only for invariant-bearing contexts -/

/-- Preparation correctness at an actual schedule position, restricted to
    contexts satisfying the proved history and prepare-state invariants.
    Unlike the previous global law, this does not claim anything about
    arbitrary malformed merge states. -/
def ReachableScheduledPrepareCountLaw
    (graph schedule : EventGraph) : Prop :=
  ∀ done future next (ctx : ReplayContext) (prepared : MergeState),
    schedule = done ++ next :: future →
    ctx.applied = done →
    ReplayPrepareInvariant ctx →
    ReplayContextHasFullHistory ctx →
    prepareForEvent ctx.merge graph ctx.applied ctx.prepareVersion next =
      some prepared →
    PrepareStateMatchesVersion prepared (parentVersionIds graph next)

/-! ## Restrict the missing deletion law to replay-state invariants -/

/-- A still-unproved, *reachable-state* obligation for applying a new deletion.
    It explicitly requires the provenance and count invariants of the state
    reached in the actual scheduler prefix, rather than arbitrary merge logs. -/
def ReachableScheduledDeletionApplyLaw
    (graph schedule : EventGraph) : Prop :=
  ∀ done future next (ctx : ReplayContext) (prepared merged : MergeState)
      (index : Nat),
    schedule = done ++ next :: future →
    ctx.applied = done →
    ReplayPrepareInvariant ctx →
    ReplayContextHasFullHistory ctx →
    next.op = .delete index →
    prepareForEvent ctx.merge graph ctx.applied ctx.prepareVersion next =
      some prepared →
    PrepareStateMatchesVersion prepared (parentVersionIds graph next) →
    applyNewEvent prepared next = some merged →
    PrepareStateMatchesVersion merged
      (next.id :: parentVersionIds graph next)

/-! ## Replay induction using only honest insertion and deletion obligations -/

/-- In a successful replay segment, complete history and prepare correctness
    are preserved assuming the scheduled prepare law and the *restricted*
    deletion apply law. Insertion apply correctness is proved above. -/
private theorem reachable_replay_segment_preserves_invariants
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepareLaw : ReachableScheduledPrepareCountLaw graph schedule)
    (hdeleteLaw : ReachableScheduledDeletionApplyLaw graph schedule)
    (done remaining : EventGraph) (ctx finish : ReplayContext)
    (hsplit : schedule = done ++ remaining)
    (happlied : ctx.applied = done)
    (hinv : ReplayPrepareInvariant ctx ∧ ReplayContextHasFullHistory ctx)
    (hrun : remaining.foldlM (replayOneEvent graph) ctx = some finish) :
    ReplayPrepareInvariant finish ∧ ReplayContextHasFullHistory finish := by
  induction remaining generalizing done ctx with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hinv
  | cons next rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph ctx next with
      | none =>
          simp [hstep] at hrun
      | some nextCtx =>
          have htail : rest.foldlM (replayOneEvent graph) nextCtx =
              some finish := by
            simpa [hstep] using hrun
          obtain ⟨prepared, hprepareStep, happlyStep⟩ :=
            replayOneEvent_has_intermediate_states graph ctx nextCtx next hstep
          have hprepared : PrepareStateMatchesVersion prepared
              (parentVersionIds graph next) :=
            hprepareLaw done rest next ctx prepared hsplit
              happlied hinv.1 hinv.2 hprepareStep
          have hfresh : ∀ prior, prior ∈ ctx.applied →
              prior.id ≠ next.id := by
            intro prior hprior
            apply topologicalEvents_fresh_at_prefix
              graph schedule done rest next hschedule hsplit
            rw [happlied] at hprior
            exact hprior
          have hpreparedOrigins :=
            prepareForEvent_preserves_provenance_and_targets
              ctx.merge prepared graph ctx.applied ctx.prepareVersion
              next hinv.2.1.1 hinv.2.1.2 hprepareStep
          have hpreparedHistory :
              DeletionIdsInHistory ctx.applied prepared :=
            prepareForEvent_preserves_deletion_history
              graph ctx.applied ctx.merge prepared ctx.prepareVersion
              next hinv.2.2 hprepareStep
          have hmergedCounts : PrepareStateMatchesVersion nextCtx.merge
              (next.id :: parentVersionIds graph next) := by
            cases hop : next.op with
            | insert index value =>
                exact fresh_insertion_application_preserves_prepare_counts
                  ctx.applied prepared nextCtx.merge
                  (parentVersionIds graph next) next index value
                  hpreparedOrigins.1 hpreparedOrigins.2
                  hpreparedHistory hfresh hprepared hop happlyStep
            | delete index =>
                exact hdeleteLaw done rest next ctx prepared
                  nextCtx.merge index hsplit happlied hinv.1 hinv.2
                  hop hprepareStep hprepared happlyStep
          have hnextCount : ReplayPrepareInvariant nextCtx := by
            change PrepareStateMatchesVersion nextCtx.merge
              nextCtx.prepareVersion
            rw [replayOneEvent_version_exact graph ctx nextCtx next hstep]
            exact hmergedCounts
          have hcountReady :
              ∀ (index : Nat) (value : Char) (candidate : MergeState),
                next.op = .insert index value →
                prepareForEvent ctx.merge graph ctx.applied
                  ctx.prepareVersion next = some candidate →
                PrepareStateMatchesVersion candidate
                  (parentVersionIds graph next) := by
            intro index value candidate _ hcand
            exact hprepareLaw done rest next ctx candidate hsplit
              happlied hinv.1 hinv.2 hcand
          have hready : ReplayInsertionReady graph ctx next :=
            replayInsertionReady_from_history_and_counts
              graph ctx next hinv.2.2 hfresh hcountReady
          have hnextHistory : ReplayContextHasFullHistory nextCtx :=
            replayOneEvent_preserves_full_history_if_ready
              graph ctx nextCtx next hinv.2 hready hstep
          have hnextApplied : nextCtx.applied = done ++ [next] := by
            rw [replayOneEvent_applied_exact graph ctx nextCtx next hstep,
              happlied]
          have hnextSplit : schedule = (done ++ [next]) ++ rest := by
            simpa [List.append_assoc] using hsplit
          exact ih (done ++ [next]) nextCtx hnextSplit
            hnextApplied ⟨hnextCount, hnextHistory⟩ htail

/-- The actual topological replay fold needs no globally quantified
    insertion-apply law. Its only remaining semantic laws concern preparation
    and deletion application to valid reachable contexts. -/
theorem reachable_scheduled_replay_core_invariants
    (graph schedule : EventGraph) (finish : ReplayContext)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepareLaw : ReachableScheduledPrepareCountLaw graph schedule)
    (hdeleteLaw : ReachableScheduledDeletionApplyLaw graph schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    ReplayPrepareInvariant finish ∧ ReplayContextHasFullHistory finish := by
  exact reachable_replay_segment_preserves_invariants
    graph schedule hschedule hprepareLaw hdeleteLaw
    [] schedule emptyReplayContext finish
    (by simp) rfl
    ⟨emptyReplayContext_prepare_invariant,
      emptyReplayContext_has_full_history⟩ hrun

/-- An observable partial correctness theorem using the corrected
    reachable-state proof boundary. It concerns the actual executable. -/
theorem executable_replay_partial_soundness_of_reachable_laws
    (graph : EventGraph) (doc : TaggedDocument)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerTagged graph = some doc)
    (hprepare : ∀ schedule, topologicalEvents graph = some schedule →
      ReachableScheduledPrepareCountLaw graph schedule)
    (hdelete : ∀ schedule, topologicalEvents graph = some schedule →
      ReachableScheduledDeletionApplyLaw graph schedule) :
    (doc.map Prod.fst).Nodup ∧
    TaggedOutputHasInsertionOrigins graph doc ∧
    replayEgWalker graph = some (doc.map Prod.snd) := by
  obtain ⟨schedule, result, hschedule, hrun, happlied, _, hdoc⟩ :=
    replayEgWalkerTagged_has_execution graph doc hreplay
  have hfull := (reachable_scheduled_replay_core_invariants
    graph schedule result hschedule
    (hprepare schedule hschedule) (hdelete schedule hschedule) hrun).2
  have horigins : TaggedOutputHasInsertionOrigins graph doc := by
    intro id c hmem
    have htag : (id, c) ∈ effectTaggedDocument result.merge.items := by
      rw [hdoc]
      exact hmem
    obtain ⟨item, hitem, hid, _, _⟩ :=
      effectTaggedDocument_member_origin result.merge.items id c htag
    obtain ⟨event, hevApplied, heid, index, value, hop⟩ :=
      hfull.1.1 item hitem
    have hevSchedule : event ∈ schedule := by
      rw [← happlied]
      exact hevApplied
    exact ⟨event,
      topologicalEvents_only_input_events graph schedule event
        hschedule hevSchedule,
      heid.trans hid, index, value, hop⟩
  exact ⟨replayEgWalkerTagged_unique_ids graph doc hreplay,
    horigins, replayEgWalkerTagged_agrees_with_plain graph doc hreplay⟩

end EgWalker
