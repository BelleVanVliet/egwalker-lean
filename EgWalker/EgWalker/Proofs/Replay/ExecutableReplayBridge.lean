import EgWalker.Proofs.Causal.PrepareCountLaws
import EgWalker.Proofs.Replay.ReplayHistory

/-!
# From causal replay laws to observable executable guarantees

The two local count laws remain obligations. Given those laws for the
real scheduler, we derive insertion readiness, replay-history provenance,
and soundness properties of the actual Option-valued tagged API.

These theorems do not claim the strong list specification.
-/
namespace EgWalker

/-- A successful scheduled step cannot reuse any ID already applied by its
    actual replay context. The scheduler supplies this fact. -/
theorem scheduled_replay_next_id_fresh
    (graph schedule before after : EventGraph) (next : Event)
    (ctx : ReplayContext)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ next :: after)
    (hprefix : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx) :
    ∀ prior, prior ∈ ctx.applied → prior.id ≠ next.id :=
  scheduledReplay_next_fresh graph schedule before after next ctx hschedule hsplit hprefix

/-- Given prepare-count reconstruction, insertion readiness for a real
    scheduled prefix is not an extra assumption. The scheduler proves ID
    freshness and prior deletion records cannot mention a fresh ID. -/
theorem scheduled_replay_insertion_ready_of_count_law
    (graph schedule before after : EventGraph) (next : Event)
    (ctx : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ next :: after)
    (hprepareLaw : ScheduledPrepareCountLaw graph schedule)
    (hprefix : before.foldlM (replayOneEvent graph)
      emptyReplayContext = some ctx)
    (hcount : ReplayPrepareInvariant ctx) :
    ReplayInsertionReady graph ctx next := by
  have hshape := replayFold_prefix_shape graph before ctx hprefix
  have hfresh := scheduled_replay_next_id_fresh
    graph schedule before after next ctx hschedule hsplit hprefix
  have hhistory := replayPrefix_preserves_deletion_id_history
    graph before ctx hprefix
  apply replayInsertionReady_from_history_and_counts
    graph ctx next hhistory hfresh
  intro index value prepared _ hrun
  have hchange : changePrepareVersion ctx.merge before
      ctx.prepareVersion (parentVersionIds graph next) = some prepared := by
    rw [hshape.1] at hrun
    rw [prepareForScheduledEvent_eq_change
      graph schedule before after next ctx.merge ctx.prepareVersion
      hvalid hschedule hsplit] at hrun
    exact hrun
  exact hprepareLaw before after next ctx prepared
    hsplit hshape.1 hcount hchange

/-- Induction on the *actual executable fold*: the two local count laws
    imply both prepare-count correctness and full historical provenance
    after every successful segment of a topological schedule. -/
private theorem scheduled_replay_segment_has_core_invariants
    (graph schedule : EventGraph)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepareLaw : ScheduledPrepareCountLaw graph schedule)
    (happlyLaw : ScheduledApplyCountLaw graph schedule)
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
          have hguard := prepareForScheduledEvent_eq_change
            graph schedule done rest next ctx.merge ctx.prepareVersion
            hvalid hschedule hsplit
          obtain ⟨prepared, hprepareStep, happlyStep⟩ :=
            replayOneEvent_has_intermediate_states graph ctx nextCtx next hstep
          have hchange : changePrepareVersion ctx.merge done
              ctx.prepareVersion (parentVersionIds graph next) = some prepared := by
            rw [happlied] at hprepareStep
            rw [hguard] at hprepareStep
            exact hprepareStep
          have hprepared : PrepareStateMatchesVersion prepared
              (parentVersionIds graph next) :=
            hprepareLaw done rest next ctx prepared hsplit
              happlied hinv.1 hchange
          have hnextCount : ReplayPrepareInvariant nextCtx := by
            change PrepareStateMatchesVersion nextCtx.merge nextCtx.prepareVersion
            rw [replayOneEvent_version_exact graph ctx nextCtx next hstep]
            exact happlyLaw done rest next prepared nextCtx.merge
              hsplit hprepared happlyStep
          have hfresh : ∀ prior, prior ∈ ctx.applied →
              prior.id ≠ next.id := by
            intro prior hprior
            apply topologicalEvents_fresh_at_prefix
              graph schedule done rest next hschedule hsplit
            rw [happlied] at hprior
            exact hprior
          have hcountReady :
              ∀ (index : Nat) (value : Char) (candidate : MergeState),
                next.op = .insert index value →
                prepareForEvent ctx.merge graph ctx.applied
                  ctx.prepareVersion next = some candidate →
                PrepareStateMatchesVersion candidate
                  (parentVersionIds graph next) := by
            intro index value candidate _ hcand
            rw [happlied] at hcand
            rw [hguard] at hcand
            exact hprepareLaw done rest next ctx candidate hsplit
              happlied hinv.1 hcand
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

/-- The real scheduled fold preserves complete insertion/deletion provenance,
    *without assuming a separate insertion-readiness law*. Only the two
    outstanding local semantic count laws are required. -/
theorem scheduled_replay_core_invariants_of_count_laws
    (graph schedule : EventGraph) (finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hprepareLaw : ScheduledPrepareCountLaw graph schedule)
    (happlyLaw : ScheduledApplyCountLaw graph schedule)
    (hrun : schedule.foldlM (replayOneEvent graph)
      emptyReplayContext = some finish) :
    ReplayPrepareInvariant finish ∧ ReplayContextHasFullHistory finish := by
  exact scheduled_replay_segment_has_core_invariants
    graph schedule hvalid hschedule hprepareLaw happlyLaw
    [] schedule emptyReplayContext finish
    (by simp) rfl
    ⟨emptyReplayContext_prepare_invariant,
      emptyReplayContext_has_full_history⟩ hrun

/-- A useful, weaker-than-strong-list specification: each visible ID
    originates in an actual insertion event of the input graph. This does
    NOT yet establish that the output character has the inserted value. -/
def TaggedOutputHasInsertionOrigins
    (graph : EventGraph) (doc : TaggedDocument) : Prop :=
  ∀ id c, (id, c) ∈ doc →
    ∃ event, event ∈ graph ∧ event.id = id ∧
      ∃ index value, event.op = .insert index value

/-- Observable origin soundness for the actual executable tagged replay,
    conditional only on the two local count laws. -/
theorem executable_tagged_replay_has_insertion_origins
    (graph : EventGraph) (doc : TaggedDocument)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerTagged graph = some doc)
    (hlaws : ∀ schedule, topologicalEvents graph = some schedule →
      ScheduledPrepareCountLaw graph schedule ∧
      ScheduledApplyCountLaw graph schedule) :
    TaggedOutputHasInsertionOrigins graph doc := by
  obtain ⟨schedule, result, hschedule, hrun, happlied, _, hdoc⟩ :=
    replayEgWalkerTagged_has_execution graph doc hreplay
  obtain ⟨hprepareLaw, happlyLaw⟩ := hlaws schedule hschedule
  have hfull := (scheduled_replay_core_invariants_of_count_laws
    graph schedule result hvalid hschedule
    hprepareLaw happlyLaw hrun).2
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

/-- A genuine executable contract: no repeated visible IDs, no ID without
    an insertion origin, and agreement between tagged and plain output.
    The origin clause requires the still-outstanding local semantic laws. -/
theorem executable_replay_partial_soundness_of_count_laws
    (graph : EventGraph) (doc : TaggedDocument)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerTagged graph = some doc)
    (hlaws : ∀ schedule, topologicalEvents graph = some schedule →
      ScheduledPrepareCountLaw graph schedule ∧
      ScheduledApplyCountLaw graph schedule) :
    (doc.map Prod.fst).Nodup ∧
    TaggedOutputHasInsertionOrigins graph doc ∧
    replayEgWalker graph = some (doc.map Prod.snd) := by
  exact ⟨replayEgWalkerTagged_unique_ids graph doc hreplay,
    executable_tagged_replay_has_insertion_origins
      graph doc hvalid hreplay hlaws,
    replayEgWalkerTagged_agrees_with_plain graph doc hreplay⟩

end EgWalker
