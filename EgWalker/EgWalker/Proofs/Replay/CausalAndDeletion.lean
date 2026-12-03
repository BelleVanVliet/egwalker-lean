import EgWalker.ReplaySteps
import EgWalker.Versions

/-!
# CausalAndDeletion

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker


/-!
# Eg-walker Correctness Theorems

Checkpoint 2: Executable implementation and initial proofs.

This file contains:
1. Causal closure of document versions.
2. Correctness of deletion-target resolution.
3. The main strong list specification theorem (unfinished).
4. Planned correctness properties for future checkpoints.

The executable Eg-walker implementation is defined in the
PrepareEffect, ReplaySteps, ReplaySchedule, and ReplayEngine modules.

No correctness results are assumed as axioms.
-/

-- ============================================================
-- 1. Causal closure of document versions
-- ============================================================

/--
Every version represented by a frontier is causally closed.

If event `b` belongs to a version and event `a` happened before
`b`, then `a` also belongs to that version.

Proof strategy:
Consider how `b` belongs to the version. Either `b` is directly
in the frontier, or `b` happens before a frontier event. In both
cases, transitivity of causal ordering establishes that `a`
belongs to the version.
-/
theorem version_causally_closed
    (graph : EventGraph)
    (frontier : Frontier) :
    CausallyClosed graph frontier := by
  intro a b hb hab
  rcases hb with hfront | ⟨tip, htip, hbefore⟩
  · exact Or.inr ⟨b, hfront, hab⟩
  · exact Or.inr
      ⟨tip, htip, HappensBefore.trans hab hbefore⟩


-- ============================================================
-- 2. Deletion-target resolution correctness
-- ============================================================

/--
A deletion must identify the insertion visible at the requested
index in the author's prepare version, rather than interpreting
that index in the merged effect version.

This theorem states that resolving a deletion and extracting its
recorded target returns exactly the insertion ID found at the
requested prepare-version index.

It covers both successful lookups and invalid indices.

Proof strategy:
Unfold deletion resolution and split on whether the prepare-index
lookup succeeds. A failed lookup produces `none`. A successful
lookup records precisely the insertion ID returned by that lookup.

This is a foundational lemma for the stronger concurrency-related
deletion correctness theorem.
-/
theorem resolveDeletion_target_correct
    (items : MergeItems)
    (deletionId : EventId)
    (index : Nat) :
    (resolveDeletion items deletionId index).map
      RecordedDeletion.targetId =
    insertionAtPrepareIndex items index := by
  unfold resolveDeletion
  cases h : insertionAtPrepareIndex items index with
  | none =>
      simp
  | some targetId =>
      simp

/--
When the executable applies a new deletion successfully, the deletion record
in the resulting merge state names exactly the insertion at the requested
position in the *old prepare version*.

The statement makes no assumption that prepare and effect versions have the
same visible positions. Consequently it applies when a concurrent insertion
is already visible in the effect document but absent from the author's causal
prepare context. In that case the numeric index is still resolved against the
author's intended character, and the stable insertion ID is retained for
later retreat and advance steps.

Proof strategy:
Unfold the executable `applyNewDeletion`. Successful execution rules out its
rejection branches, so `resolveDeletion` returns the prepare-index target and
the function conses that exact record onto the deletion table. Looking up the
new deletion ID therefore returns the same target as the original
prepare-index lookup.
-/
theorem applyNewDeletion_records_prepare_target
    (state : MergeState)
    (deletionId : EventId)
    (index : Nat)
    (after : MergeState)
    (happly : applyNewDeletion state deletionId index = some after) :
    recordedDeletionTarget after deletionId =
      insertionAtPrepareIndex state.items index := by
  unfold applyNewDeletion at happly
  split at happly
  · simp_all
  · simp only [resolveDeletion, Option.bind_eq_bind] at happly
    cases htarget : insertionAtPrepareIndex state.items index with
    | none => simp [htarget] at happly
    | some targetId =>
      simp [htarget] at happly
      cases hitem : findMergeItem state.items targetId with
      | none => simp [hitem] at happly
      | some item =>
        simp [hitem] at happly
        rcases happly with ⟨_, happly⟩
        cases hreplace : replaceMergeItem state.items
              { item with prepareCount := item.prepareCount + 1,
                          effectVisible := false } with
        | none => simp [hreplace] at happly
        | some items =>
          simp [hreplace] at happly
          subst after
          cases deletionId with
          | mk replica seq =>
            have hself :
                (({ replica := replica, seq := seq } : EventId) ==
                  { replica := replica, seq := seq }) = true := by
              change (replica == replica && seq == seq) = true
              simp
            simp [recordedDeletionTarget, hself]

/--
The general deletion-target theorem applies to the repository's explicit
concurrent-edit state: `X` is effect-visible but prepare-invisible, while
`A` is visible in both views. Deleting prepare index zero therefore records
`A`'s insertion ID, rather than the effect document's first ID (`X`).

This is a concrete executable regression theorem for the central concurrency
scenario. Its assumptions are embodied by `concurrentIndexExample`; the
conclusion is about the actual result of `applyNewDeletion`. It matters
because reusing the numeric index in the effect state would select `X` and
violate the author's deletion intent.

Proof strategy:
Evaluate the closed, finite executable expression by Lean's kernel
reduction. The preceding general theorem explains why this behavior holds for
arbitrary successful states; this corollary checks the intentionally
different prepare/effect positions used in the example.
-/
theorem concurrent_deletion_records_prepare_target :
    (applyNewDeletion exampleDeletionState { replica := 1, seq := 2 } 0).bind
        (fun state => recordedDeletionTarget state { replica := 1, seq := 2 }) =
      some { replica := 1, seq := 1 } := by
  decide


/--
When Alice deletes 'A' from her prepare version, the merged
effect document removes 'A' while preserving the concurrent
insertion 'X'.

Before deletion:
  Prepare: "A"
  Effect:  "XA"

After deletion:
  Prepare: ""
  Effect:  "X"
-/
theorem concurrent_deletion_effect_correct :
    (applyNewDeletion exampleDeletionState
      { replica := 1, seq := 2 } 0).map
        (fun state => effectText state.items) =
      some ['X'] := by
  decide


theorem prepareCount_change_preserves_effect_visibility
    (item : MergeItem) (count : Nat) :
    visibleInEffect { item with prepareCount := count } =
      visibleInEffect item := by
  rfl


/--
Changing the prepare counts of every character does not
change the merged effect document.
-/

theorem prepareCounts_preserve_effectText
    (items : MergeItems) (count : Nat) :
    effectText
        (items.map (fun item =>
          { item with prepareCount := count })) =
      effectText items := by
  induction items with
  | nil =>
      rfl
  | cons item rest ih =>
      simp only [effectText] at ih ⊢
      simp only [List.map_cons, List.filter_cons]
      by_cases h : item.effectVisible = true
      · simp [visibleInEffect, h, ih]
      · simp [visibleInEffect, h, ih]


/--
Retreating an insertion changes the prepare version
but preserves the merged effect document.
-/
theorem retreatInsertion_example_preserves_effect :
    (retreatInsertion [sampleItem] sampleItem.id).map
      effectText =
    some (effectText [sampleItem]) := by
  decide


/--
Changing the prepare count of a character selected by
insertion ID does not change the effect document.
-/
theorem update_prepare_at_id_preserves_effectText
    (items : MergeItems) (id : EventId) (count : Nat) :
    effectText
        (items.map (fun item =>
          if item.id == id then
            { item with prepareCount := count }
          else
            item)) =
      effectText items := by
  induction items with
  | nil =>
      rfl
  | cons item rest ih =>
      simp only [effectText] at ih
      simp only [List.map_cons]
      cases hId : (item.id == id) <;>
        cases hVis : item.effectVisible <;>
        simp [effectText, List.filter_cons,
          List.map_cons, visibleInEffect, hVis, ih]



-- ============================================================
-- Retreat and advance: executable correctness cases
-- ============================================================

/--
Retreat removes an insertion from the prepare version.
-/
theorem retreatInsertion_removes_from_prepare :
    (retreatInsertion [sampleItem] sampleItem.id).map
      prepareText = some [] := by
  decide

/--
Retreat preserves the effect version.
-/
theorem retreatInsertion_preserves_sample_effect :
    (retreatInsertion [sampleItem] sampleItem.id).map
      effectText = some ['A'] := by
  decide

/--
Retreat followed by advance restores the original
internal character record.
-/
theorem retreat_advance_insertion_roundtrip :
    ((retreatInsertion [sampleItem] sampleItem.id).bind
      (fun items => advanceInsertion items sampleItem.id)) =
      some [sampleItem] := by
  decide

/--
Retreating a recorded deletion preserves the merged
effect document even though its prepare state changes.
-/
theorem retreatRecordedDeletion_example_preserves_effect :
    (exampleAfterDeletion.bind
      (fun state =>
        retreatRecordedDeletion state
          { replica := 1, seq := 2 })).map
      (fun state => effectText state.items) =
    some ['X'] := by
  decide


-- ============================================================
-- General prepare-state preservation
-- ============================================================

/--
Changing the prepare count of every record, using an
arbitrary function, preserves the merged effect document.
-/
theorem arbitrary_prepare_changes_preserve_effectText
    (items : MergeItems) (f : MergeItem → Nat) :
    effectText
      (items.map (fun item =>
        { item with prepareCount := f item })) =
    effectText items := by
  induction items with
  | nil =>
      rfl
  | cons item rest ih =>
      simp only [effectText] at ih
      simp only [List.map_cons]
      cases hVis : item.effectVisible <;>
        simp [effectText, List.filter_cons,
          List.map_cons, visibleInEffect, hVis, ih]

/--
Setting prepare counts to zero, as when retreating
insertions, preserves the effect document.
-/
theorem zero_prepare_preserves_effectText
    (items : MergeItems) :
    effectText
      (items.map (fun item =>
        { item with prepareCount := 0 })) =
    effectText items := by
  exact arbitrary_prepare_changes_preserve_effectText
    items (fun _ => 0)

/--
Increasing prepare counts, as when advancing recorded
deletions, preserves the effect document.
-/
theorem increment_prepare_preserves_effectText
    (items : MergeItems) :
    effectText
      (items.map (fun item =>
        { item with prepareCount := item.prepareCount + 1 })) =
    effectText items := by
  exact arbitrary_prepare_changes_preserve_effectText
    items (fun item => item.prepareCount + 1)

/--
Decreasing positive prepare counts, as when retreating
recorded deletions, preserves the effect document.
-/
theorem decrement_prepare_preserves_effectText
    (items : MergeItems) :
    effectText
      (items.map (fun item =>
        { item with prepareCount := item.prepareCount - 1 })) =
    effectText items := by
  exact arbitrary_prepare_changes_preserve_effectText
    items (fun item => item.prepareCount - 1)

end EgWalker
