import EgWalker.Proofs.Replay.EffectPreservation
import EgWalker.Proofs.Replay.PrepareReconstruction

/-!
# CombinedInvariants

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section BG: Combined prepare-version preservation
-- ============================================================

/--
A successful prepare-version change preserves:

1. The merged effect document.
2. Unique insertion identities.
3. Correct representation of the requested causal version,
   PROVIDED the local transition and schedule reconstruction
   obligations are satisfied.

The first two properties are unconditional consequences
of successful execution from a unique-ID state.

The third uses the conditional reconstruction theorem
from Section AU.
-/
theorem changePrepareVersion_combined_correctness
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueMergeIds state.items)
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
    PrepareStateMatchesVersion after newVersion ∧
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  have hprepared :
      PrepareStateMatchesVersion after newVersion :=
    changePrepareVersion_matches_target
      state after applied oldVersion newVersion
      hmatch hretreat hadvance hschedule hchange

  have hpreserved :
      effectText after.items = effectText state.items ∧
      UniqueMergeIds after.items :=
    changePrepareVersion_correct_unique
      state after applied oldVersion newVersion
      hunique hchange

  exact ⟨hprepared, hpreserved.1, hpreserved.2⟩


-- ============================================================
-- Section BH: Combined event-preparation correctness
-- ============================================================

/--
Successful preparation for an editing event preserves
the merged effect document and unique insertion IDs.

It also reconstructs the event's causal parent version,
provided the local reconstruction and scheduler
obligations are satisfied.

This combines the existing preservation results with
the conditional version-reconstruction theorem.
-/
theorem prepareForEvent_combined_correctness
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hunique : UniqueMergeIds state.items)
    (hmatch :
      PrepareStateMatchesVersion state currentVersion)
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
      (parentVersionIds fullGraph next) ∧
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  have hprepared :
      PrepareStateMatchesVersion after
        (parentVersionIds fullGraph next) :=
    prepareForEvent_matches_parents
      state after fullGraph applied
      currentVersion next
      hmatch hretreat hadvance hschedule hprepare

  have hpreserved :
      effectText after.items = effectText state.items ∧
      UniqueMergeIds after.items :=
    prepareForEvent_correct_unique
      state after fullGraph applied
      currentVersion next
      hunique hprepare

  exact ⟨hprepared, hpreserved.1, hpreserved.2⟩

end EgWalker
