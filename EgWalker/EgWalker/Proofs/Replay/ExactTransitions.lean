import EgWalker.Proofs.Replay.EffectPreservation
import EgWalker.Proofs.Replay.VersionsAndCounts

/-!
# ExactTransitions

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section AQ: Insertion retreat invariants
-- ============================================================

/--
A successful insertion retreat:
1. Sets the selected record's prepare count to zero.
2. Preserves the merged effect document.
3. Preserves unique insertion IDs.

The effect state is not rolled back.
-/
theorem retreatInsertion_exact_invariants
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hunique : UniqueMergeIds items)
    (hfind : findMergeItem items id = some item)
    (hretreat : retreatInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 0 }
        else x) ∧
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  have hshape :=
    retreatInsertion_exact_update
      items after id item hfind hretreat

  have hcorrect :=
    retreatInsertion_correct_unique
      items after id hunique hretreat

  exact ⟨hshape, hcorrect.1, hcorrect.2⟩


-- ============================================================
-- Section AR: Insertion advance invariants
-- ============================================================

/--
A successful insertion advance:
1. Restores the selected record's prepare count to one.
2. Preserves the merged effect document.
3. Preserves unique insertion IDs.

Advancing an existing insertion does not insert a second
copy into the effect document.
-/
theorem advanceInsertion_exact_invariants
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hunique : UniqueMergeIds items)
    (hfind : findMergeItem items id = some item)
    (hadvance : advanceInsertion items id = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := 1 }
        else x) ∧
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  have hshape :=
    advanceInsertion_exact_update
      items after id item hfind hadvance

  have hcorrect :=
    advanceInsertion_correct_unique
      items after id hunique hadvance

  exact ⟨hshape, hcorrect.1, hcorrect.2⟩


-- ============================================================
-- Section AS: Deletion retreat invariants
-- ============================================================

/--
Successfully retreating a deletion:
1. Decrements its target's prepare count.
2. Preserves the merged effect document.
3. Preserves unique insertion IDs.

Retreat is a temporary prepare-state operation,
not a reversal of the merged deletion effect.
-/
theorem retreatDeletion_exact_invariants
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hunique : UniqueMergeIds items)
    (hfind : findMergeItem items target = some item)
    (hretreat : retreatDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount - 1 }
        else x) ∧
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  have hshape :=
    retreatDeletion_exact_update
      items after target item hfind hretreat

  have hcorrect :=
    retreatDeletion_correct_unique
      items after target hunique hretreat

  exact ⟨hshape, hcorrect.1, hcorrect.2⟩


-- ============================================================
-- Section AT: Deletion advance invariants
-- ============================================================

/--
Successfully advancing a recorded deletion:
1. Increments its target's prepare count.
2. Preserves the merged effect document.
3. Preserves unique insertion IDs.

The deletion's existing effect is not reapplied.
-/
theorem advanceDeletion_exact_invariants
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hunique : UniqueMergeIds items)
    (hfind : findMergeItem items target = some item)
    (hadvance : advanceDeletion items target = some after) :
    after =
      items.map (fun x =>
        if x.id == item.id then
          { item with
            prepareCount := item.prepareCount + 1 }
        else x) ∧
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  have hshape :=
    advanceDeletion_exact_update
      items after target item hfind hadvance

  have hcorrect :=
    advanceDeletion_correct_unique
      items after target hunique hadvance

  exact ⟨hshape, hcorrect.1, hcorrect.2⟩

end EgWalker
