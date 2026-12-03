import EgWalker.Proofs.Basic.ListLemmas
import EgWalker.Proofs.Replay.VersionsAndCounts

/-!
# PrepareReconstruction

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section AU: Prepare-version reconstruction
-- ============================================================

/--
Removing an event's contribution from the mathematical
description of a prepare version.

This models the version-level effect of retreat.
-/
def retreatVersionStep
    (version : List EventId)
    (event : Event) : List EventId :=
  version.erase event.id

/--
Adding an event's contribution to the mathematical
description of a prepare version.

This models the version-level effect of advance.
-/
def advanceVersionStep
    (version : List EventId)
    (event : Event) : List EventId :=
  event.id :: version

/--
A successful prepare-version transition reconstructs
the target version, provided that:

1. The starting prepare state matches the old version.
2. Every successful retreat preserves the invariant
   for the correspondingly reduced version.
3. Every successful advance preserves the invariant
   for the correspondingly extended version.
4. The retreat/advance schedule represents exactly
   the target version.

The per-event correctness and schedule obligations
must be established separately for Eg-walker's
actual transitions.
-/
theorem changePrepareVersion_matches_target
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hmatch :
      PrepareStateMatchesVersion state oldVersion)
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
        ((eventsToAdvance applied
            oldVersion newVersion).foldl
          advanceVersionStep
          ((eventsToRetreat applied
              oldVersion newVersion).foldl
            retreatVersionStep oldVersion))
        newVersion)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    PrepareStateMatchesVersion after newVersion := by
  unfold changePrepareVersion at hchange
  simp only [Option.bind_eq_bind] at hchange

  cases hmiddle :
      (eventsToRetreat applied
        oldVersion newVersion).foldlM
          retreatAppliedEvent state with
  | none =>
      simp [hmiddle] at hchange

  | some middle =>
      have hmiddleMatch :
          PrepareStateMatchesVersion middle
            ((eventsToRetreat applied
                oldVersion newVersion).foldl
              retreatVersionStep oldVersion) :=
        foldlM_tracks_version
          (eventsToRetreat applied
            oldVersion newVersion)
          retreatAppliedEvent
          retreatVersionStep
          PrepareStateMatchesVersion
          hretreat
          state middle oldVersion
          hmatch hmiddle

      have hadvanceRun :
          (eventsToAdvance applied
            oldVersion newVersion).foldlM
              advanceAppliedEvent middle =
            some after := by
        simpa [hmiddle] using hchange

      have hfinalMatch :
          PrepareStateMatchesVersion after
            ((eventsToAdvance applied
                oldVersion newVersion).foldl
              advanceVersionStep
              ((eventsToRetreat applied
                  oldVersion newVersion).foldl
                retreatVersionStep oldVersion)) :=
        foldlM_tracks_version
          (eventsToAdvance applied
            oldVersion newVersion)
          advanceAppliedEvent
          advanceVersionStep
          PrepareStateMatchesVersion
          hadvance
          middle after
          ((eventsToRetreat applied
              oldVersion newVersion).foldl
            retreatVersionStep oldVersion)
          hmiddleMatch hadvanceRun

      exact prepareStateMatches_equivalent_version
        after
        ((eventsToAdvance applied
            oldVersion newVersion).foldl
          advanceVersionStep
          ((eventsToRetreat applied
              oldVersion newVersion).foldl
            retreatVersionStep oldVersion))
        newVersion
        hschedule hfinalMatch


-- ============================================================
-- Section AV: Preparing the next event's causal version
-- ============================================================

/--
A successful event preparation reconstructs its causal
parent version, provided the retreat/advance transitions
preserve the version-indexed prepare-state invariant
and the schedule represents the target version.

This theorem connects the general reconstruction result
to the executable prepareForEvent function.
-/
theorem prepareForEvent_matches_parents
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hmatch :
      PrepareStateMatchesVersion
        state currentVersion)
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
        ((eventsToAdvance applied
            currentVersion
            (parentVersionIds fullGraph next)).foldl
          advanceVersionStep
          ((eventsToRetreat applied
              currentVersion
              (parentVersionIds fullGraph next)).foldl
            retreatVersionStep currentVersion))
        (parentVersionIds fullGraph next))
    (hprepare :
      prepareForEvent state fullGraph applied
        currentVersion next = some after) :
    PrepareStateMatchesVersion after
      (parentVersionIds fullGraph next) := by
  unfold prepareForEvent at hprepare
  dsimp at hprepare

  by_cases hvalid :
      (parentVersionIds fullGraph next).all
        (fun id =>
          applied.any
            (fun event => event.id == id)) = true

  · simp [hvalid] at hprepare

    exact changePrepareVersion_matches_target
      state after applied
      currentVersion
      (parentVersionIds fullGraph next)
      hmatch
      hretreat
      hadvance
      hschedule
      hprepare

  · simp [hvalid] at hprepare

end EgWalker
