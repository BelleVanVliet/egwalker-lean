import EgWalker.Proofs.Replay.InsertionCounts

/-!
# Insertion-item provenance

Every allocated MergeItem must originate from an
insertion event in the applied history.

We establish:
1. Provenance in the empty state.
2. Provenance preservation when a new item is inserted
   into the list using List.insertIdx.
3. Fresh scheduled event IDs cannot identify existing
   allocated items when provenance holds.

No new axioms or sorry declarations.
-/

namespace EgWalker

def InsertionItemProvenance
    (applied : EventGraph) (state : MergeState) : Prop :=
  ∀ item, item ∈ state.items →
    ∃ event, event ∈ applied ∧
      event.id = item.id ∧
      ∃ index value, event.op = .insert index value

theorem empty_insertion_item_provenance :
    InsertionItemProvenance [] emptyMergeState := by
  intro item hitem
  simp [emptyMergeState] at hitem

/--
Adding an insertion record preserves provenance,
provided the record corresponds to the new insertion
event and the previous state already has provenance.
-/
theorem insertion_item_provenance_insertIdx
    (applied : EventGraph)
    (before after : MergeState)
    (next : Event)
    (newItem : MergeItem)
    (position : Nat)
    (hprov : InsertionItemProvenance applied before)
    (hid : newItem.id = next.id)
    (hop : ∃ index value,
      next.op = .insert index value)
    (hitems :
      after.items =
        before.items.insertIdx position newItem) :
    InsertionItemProvenance
      (applied ++ [next]) after := by
  intro item hitem

  have hinsert :
      item ∈ before.items.insertIdx position newItem := by
    rw [← hitems]
    exact hitem

  rcases mem_insertIdx_cases
      before.items position newItem item hinsert with
    heq | hold

  · subst item
    refine ⟨next, ?_, hid.symm, hop⟩
    exact List.mem_append.mpr
      (Or.inr (List.mem_singleton_self next))

  · obtain ⟨prior, hprior, hpriorId, hpriorOp⟩ :=
      hprov item hold
    refine ⟨prior, ?_, hpriorId, hpriorOp⟩
    exact List.mem_append.mpr (Or.inl hprior)

/--
If the next event ID is fresh relative to applied
history, no allocated insertion item can already
have that ID.
-/
theorem insertion_item_provenance_excludes_fresh
    (applied : EventGraph)
    (state : MergeState)
    (next : Event)
    (hprov : InsertionItemProvenance applied state)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id) :
    ∀ item, item ∈ state.items →
      item.id ≠ next.id := by
  intro item hitem
  obtain ⟨prior, hprior, hid, _⟩ :=
    hprov item hitem
  intro heq
  exact hfresh prior hprior (hid.trans heq)


/-!
## Complete count preservation for list insertion

We combine our existing expected-count lemmas with
the actual list insertion operation used to allocate
a new MergeItem.

The resulting theorem covers every item in the new
state, not just one selected item.

It requires:
* correct counts before insertion,
* unchanged deletion records,
* a fresh insertion ID,
* no old deletion with that event ID,
* no old deletion targeting the new insertion,
* a newly allocated item with prepareCount = 1,
* the exact List.insertIdx update of the items.

These are explicit hypotheses, not new axioms.

No sorry declarations.
-/

-- ============================================================
-- ICP1. Old items remain present after List.insertIdx
-- ============================================================

theorem insertion_old_item_mem_insertIdx
    (items : MergeItems)
    (position : Nat)
    (newItem item : MergeItem)
    (hmem : item ∈ items) :
    item ∈ items.insertIdx position newItem := by
  induction items generalizing position with
  | nil =>
      cases hmem
  | cons head tail ih =>
      cases position with
      | zero =>
          change item ∈ newItem :: head :: tail
          exact List.mem_cons.mpr (Or.inr hmem)
      | succ n =>
          change item ∈ head :: tail at hmem
          change item ∈ head :: tail.insertIdx n newItem
          rcases List.mem_cons.mp hmem with heq | ht
          · exact List.mem_cons.mpr (Or.inl heq)
          · exact List.mem_cons.mpr (Or.inr (ih n ht))

-- ============================================================
-- ICP2. Every item has the correct count after insertion
-- ============================================================

/--
Suppose the executable insertion's item-list update
has been established.

Then the complete prepare-count invariant is preserved
when the new insertion ID is added to the version.

This handles both:
* all previously allocated insertion records;
* the newly allocated insertion record.

The proof does not assume the desired result.
-/
theorem insertion_insertIdx_preserves_prepare_counts
    (before after : MergeState)
    (version : List EventId)
    (newItem : MergeItem)
    (position : Nat)
    (hmatch :
      PrepareStateMatchesVersion before version)
    (hitems :
      after.items =
        before.items.insertIdx position newItem)
    (hrecords :
      after.deletions = before.deletions)
    (hcount :
      newItem.prepareCount = 1)
    (hunique :
      ∀ item, item ∈ before.items →
        item.id ≠ newItem.id)
    (hfresh :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ newItem.id)
    (hnotarget :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ newItem.id) :
    PrepareStateMatchesVersion after
      (newItem.id :: version) := by

  intro item hmem

  have hinsert :
      item ∈ before.items.insertIdx position newItem := by
    rw [← hitems]
    exact hmem

  rcases mem_insertIdx_cases
      before.items position newItem item hinsert with
    heq | hold

  · subst item

    have hnoAfter :
        ∀ record, record ∈ after.deletions →
          record.targetId ≠ newItem.id := by
      intro record hr
      apply hnotarget record
      rw [← hrecords]
      exact hr

    rw [hcount]
    exact (insertion_new_expected_one
      after version newItem.id newItem
      rfl hnoAfter).symm

  · have holdCount :
        item.prepareCount =
          expectedPrepareCount before version item :=
      hmatch item hold

    have hdistinct : item.id ≠ newItem.id :=
      hunique item hold

    have hstable :
        expectedPrepareCount before
          (newItem.id :: version) item =
        expectedPrepareCount before version item :=
      insertion_existing_expected_stable
        before version newItem.id item
        hdistinct hfresh

    have hrecordsExpected :
        expectedPrepareCount after
          (newItem.id :: version) item =
        expectedPrepareCount before
          (newItem.id :: version) item :=
      expectedPrepareCount_same_deletions
        before after
        (newItem.id :: version)
        item hrecords

    calc
      item.prepareCount =
          expectedPrepareCount before version item :=
        holdCount
      _ = expectedPrepareCount before
            (newItem.id :: version) item :=
        hstable.symm
      _ = expectedPrepareCount after
            (newItem.id :: version) item :=
        hrecordsExpected.symm

-- ============================================================
-- ICP3. Combine count correctness and item provenance
-- ============================================================

/--
A correctly formed insertion step preserves both the
prepare-count invariant and insertion-item provenance.

This packages the two results needed for the later
replay-level insertion theorem.
-/
theorem insertion_insertIdx_preserves_both
    (applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (next : Event)
    (newItem : MergeItem)
    (position : Nat)
    (hprov : InsertionItemProvenance applied before)
    (hmatch : PrepareStateMatchesVersion before version)
    (hid : newItem.id = next.id)
    (hop : ∃ index value,
      next.op = .insert index value)
    (hitems :
      after.items =
        before.items.insertIdx position newItem)
    (hrecords :
      after.deletions = before.deletions)
    (hcount : newItem.prepareCount = 1)
    (hunique :
      ∀ item, item ∈ before.items →
        item.id ≠ newItem.id)
    (hfresh :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ newItem.id)
    (hnotarget :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ newItem.id) :
    InsertionItemProvenance
      (applied ++ [next]) after ∧
    PrepareStateMatchesVersion after
      (newItem.id :: version) := by

  constructor

  · exact insertion_item_provenance_insertIdx
      applied before after next newItem position
      hprov hid hop hitems

  · exact insertion_insertIdx_preserves_prepare_counts
      before after version newItem position
      hmatch hitems hrecords hcount
      hunique hfresh hnotarget

end EgWalker
