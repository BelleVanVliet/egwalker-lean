import EgWalker.Proofs.Replay.ReplayIdentity
import EgWalker.Proofs.Replay.VersionsAndCounts

/-!
# RecordAndReplayInvariants

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section BI: Deletion-record preservation across folds
-- ============================================================

/--
If every successful transition preserves the recorded
deletion table, then a successful sequence of those
transitions also preserves the table.

This theorem applies to both retreat and advance folds.
-/
theorem foldlM_preserves_deletion_records
    (events : List Event)
    (step : MergeState → Event → Option MergeState)
    (hstep : ∀ (s t : MergeState) (e : Event),
      step s e = some t →
      t.deletions = s.deletions)
    (start finish : MergeState)
    (hrun :
      events.foldlM step start = some finish) :
    finish.deletions = start.deletions := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      rfl

  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun

      cases hfirst : step start event with
      | none =>
          simp [hfirst] at hrun

      | some middle =>
          have hrest :
              rest.foldlM step middle =
                some finish := by
            simpa [hfirst] using hrun

          calc
            finish.deletions = middle.deletions :=
              ih middle hrest
            _ = start.deletions :=
              hstep start middle event hfirst


-- ============================================================
-- Section BJ: Prepare transitions preserve deletion records
-- ============================================================

/--
A successful change of prepare version preserves
the complete recorded deletion table.

Retreat and advance may change prepare counts, but
neither operation changes which insertion a previously
recorded deletion targets.

This result applies to arbitrary successful transitions,
independently of whether reconstruction is semantically
correct for the requested causal version.
-/
theorem changePrepareVersion_preserves_records
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    after.deletions = state.deletions := by
  unfold changePrepareVersion at hchange
  simp only [Option.bind_eq_bind] at hchange

  cases hmiddle :
      (eventsToRetreat applied
        oldVersion newVersion).foldlM
          retreatAppliedEvent state with

  | none =>
      simp [hmiddle] at hchange

  | some middle =>
      have hretreatRecords :
          middle.deletions = state.deletions :=
        foldlM_preserves_deletion_records
          (eventsToRetreat applied
            oldVersion newVersion)
          retreatAppliedEvent
          retreatAppliedEvent_preserves_records
          state middle hmiddle

      have hadvanceRun :
          (eventsToAdvance applied
            oldVersion newVersion).foldlM
              advanceAppliedEvent middle =
            some after := by
        simpa [hmiddle] using hchange

      have hadvanceRecords :
          after.deletions = middle.deletions :=
        foldlM_preserves_deletion_records
          (eventsToAdvance applied
            oldVersion newVersion)
          advanceAppliedEvent
          advanceAppliedEvent_preserves_records
          middle after hadvanceRun

      calc
        after.deletions = middle.deletions :=
          hadvanceRecords
        _ = state.deletions :=
          hretreatRecords


-- ============================================================
-- Section BK: Event preparation preserves deletion records
-- ============================================================

/--
Preparing the merge state for an event's causal
parents preserves all previously recorded deletion
targets.

The operation either rejects unavailable parents,
or delegates to changePrepareVersion, which preserves
the deletion table.
-/
theorem prepareForEvent_preserves_records
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hprepare :
      prepareForEvent state fullGraph applied
        currentVersion next = some after) :
    after.deletions = state.deletions := by
  unfold prepareForEvent at hprepare
  dsimp at hprepare

  by_cases hvalid :
      (parentVersionIds fullGraph next).all
        (fun id =>
          applied.any
            (fun event => event.id == id)) = true

  · simp [hvalid] at hprepare
    exact changePrepareVersion_preserves_records
      state after applied
      currentVersion
      (parentVersionIds fullGraph next)
      hprepare

  · simp [hvalid] at hprepare


-- ============================================================
-- Section BL: Combined prepare-state preservation
-- ============================================================

/--
A successful prepare-version transition preserves
three important internal correctness properties:

1. The merged effect document.
2. Unique insertion IDs.
3. The recorded deletion table.

Unlike complete prepare-state reconstruction,
these properties do not require additional
causal-ordering assumptions.
-/
theorem changePrepareVersion_preserves_core_invariants
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueMergeIds state.items)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items ∧
    after.deletions = state.deletions := by

  have hcorrect :=
    changePrepareVersion_correct_unique
      state after applied
      oldVersion newVersion
      hunique hchange

  have hrecords :=
    changePrepareVersion_preserves_records
      state after applied
      oldVersion newVersion
      hchange

  exact ⟨hcorrect.1, hcorrect.2, hrecords⟩

/--
Preparing for an event also preserves all three
core properties across successful execution.

Only the temporary prepare state may change.
The effect document, insertion identities,
and previously recorded deletion targets remain
consistent.
-/
theorem prepareForEvent_preserves_core_invariants
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hunique : UniqueMergeIds state.items)
    (hprepare :
      prepareForEvent state fullGraph applied
        currentVersion next = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items ∧
    after.deletions = state.deletions := by

  have hcorrect :=
    prepareForEvent_correct_unique
      state after fullGraph applied
      currentVersion next
      hunique hprepare

  have hrecords :=
    prepareForEvent_preserves_records
      state after fullGraph applied
      currentVersion next
      hprepare

  exact ⟨hcorrect.1, hcorrect.2, hrecords⟩


-- ============================================================
-- Section BM: Insertion replay preserves deletion history
-- ============================================================

/--
Successfully replaying a new insertion preserves the
complete table of previously recorded deletions.

Preparation preserves deletion records, and applying
a new insertion does not create or modify deletion
records.

Thus, inserting a new character cannot accidentally
change the recorded target of an earlier deletion.
-/
theorem replayOneEvent_insertion_preserves_records
    (graph : EventGraph)
    (ctx after : ReplayContext)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hreplay :
      replayOneEvent graph ctx
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    after.merge.deletions = ctx.merge.deletions := by

  unfold replayOneEvent at hreplay
  dsimp at hreplay

  cases hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion
        { id := id, parents := parents,
          op := .insert index value } with

  | none =>
      simp [hprepare] at hreplay

  | some prepared =>
      have hpreparedRecords :
          prepared.deletions = ctx.merge.deletions :=
        prepareForEvent_preserves_records
          ctx.merge prepared
          graph ctx.applied ctx.prepareVersion
          { id := id, parents := parents,
            op := .insert index value }
          hprepare

      cases happly :
          applyNewEvent prepared
            { id := id, parents := parents,
              op := .insert index value } with

      | none =>
          simp [hprepare, happly] at hreplay

      | some merged =>
          have hmergedRecords :
              merged.deletions = prepared.deletions :=
            applyNewEvent_insertion_preserves_records
              prepared merged id parents index value
              happly

          simp [hprepare, happly] at hreplay
          cases hreplay

          calc
            merged.deletions = prepared.deletions :=
              hmergedRecords
            _ = ctx.merge.deletions :=
              hpreparedRecords

end EgWalker
