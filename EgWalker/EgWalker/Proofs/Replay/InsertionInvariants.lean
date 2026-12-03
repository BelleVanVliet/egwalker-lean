import EgWalker.Proofs.Replay.InsertionProvenance

/-!
# Shape of successful executable insertion

A successful applyNewInsertion call allocates exactly
one item, inserts it at the computed destination,
and preserves the deletion-record table.

This theorem extracts facts from the executable
definition rather than assuming its output shape.

The insertion invariants are split into: `Replay/ReplayFreshness` (fresh IDs
and deletion IDs along a scheduled replay), `Replay/InsertionCounts`
(expected prepare counts under an insertion), `Replay/InsertionProvenance`
(record provenance and count preservation for `insertIdx`) and this module
(the executable insertion handler preserves the invariants).

No sorry declarations or new axioms.
-/

namespace EgWalker

/--
Successful insertion produces an item-list update
of the form List.insertIdx, where the new item has
the requested ID, character, and prepare count 1.
-/
theorem applyNewInsertion_execution_shape
    (before after : MergeState)
    (id : EventId)
    (index : Nat)
    (value : Char)
    (hrun :
      applyNewInsertion before id index value = some after) :
    ∃ (newItem : MergeItem) (position : Nat),
      after.items =
        before.items.insertIdx position newItem ∧
      after.deletions = before.deletions ∧
      newItem.id = id ∧
      newItem.value = value ∧
      newItem.prepareCount = 1 := by

  cases hduplicate :
      (findMergeItem before.items id).isSome with

  | true =>
      simp [applyNewInsertion, hduplicate] at hrun

  | false =>
      cases hgap :
          prepareGapIndex before.items index with

      | none =>
          simp [applyNewInsertion, hduplicate, hgap] at hrun

      | some gap =>
          let left : Option EventId :=
            if gap == 0 then none
            else (before.items[gap - 1]?).map MergeItem.id

          let right : Option EventId :=
            insertionRightParent before.items gap left

          let newItem : MergeItem :=
            { id := id
              value := value
              prepareCount := 1
              effectVisible := true
              originLeft := left
              rightParent := right }

          let position : Nat :=
            scanInsertionGap before.items newItem gap

          have hresult :
              some
                { before with
                  items :=
                    before.items.insertIdx
                      position newItem } =
                some after := by
            simpa [applyNewInsertion,
              hduplicate, hgap,
              left, right, newItem, position]
              using hrun

          cases hresult

          refine ⟨newItem, position, ?_, ?_, ?_, ?_, ?_⟩
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl


/-!
# Insertion correctness for the executable handler

Combine:
* actual insertion record allocation,
* insertion-item provenance,
* uniqueness of the next event ID,
* stable deletion records,
* expected prepare-count equations,
* complete List.insertIdx count preservation.

The result establishes insertion provenance and
prepare-count correctness for every allocated item.

The no-old-deletion-targeting-new-ID condition remains
an explicit hypothesis.

No new axioms or sorry declarations.
-/

/--
Under the required state-validity assumptions, successful
execution of applyNewInsertion preserves both:

1. insertion-item provenance;
2. the complete prepare-count invariant for the version
   extended by the new insertion ID.

Unlike the earlier list-level theorem, the item-list
shape is derived from the actual executable insertion.
-/
theorem applyNewInsertion_preserves_invariants
    (applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hprov :
      InsertionItemProvenance applied before)
    (hmatch :
      PrepareStateMatchesVersion before version)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ id)
    (hdeletionFresh :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ id)
    (hnoTarget :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ id)
    (hrun :
      applyNewInsertion before id index value =
        some after) :
    InsertionItemProvenance
      (applied ++
        [{ id := id, parents := parents,
           op := .insert index value }]) after ∧
    PrepareStateMatchesVersion after
      (id :: version) := by

  obtain
    ⟨newItem, position, hitems,
      hrecords, hitemId, _, hcount⟩ :=
    applyNewInsertion_execution_shape
      before after id index value hrun

  let next : Event :=
    { id := id
      parents := parents
      op := .insert index value }

  have hnextFresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id := by
    intro prior hprior
    exact hfresh prior hprior

  have hunique :
      ∀ item, item ∈ before.items →
        item.id ≠ newItem.id := by
    intro item hitem heq

    have hnot :
        item.id ≠ next.id :=
      insertion_item_provenance_excludes_fresh
        applied before next
        hprov hnextFresh item hitem

    apply hnot
    exact heq.trans hitemId

  have hdeletionFreshNew :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ newItem.id := by
    intro record hrecord heq
    exact hdeletionFresh record hrecord
      (heq.trans hitemId)

  have hnoTargetNew :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ newItem.id := by
    intro record hrecord heq
    exact hnoTarget record hrecord
      (heq.trans hitemId)

  have hop :
      ∃ i v, next.op = .insert i v :=
    ⟨index, value, rfl⟩

  have hresult :=
    insertion_insertIdx_preserves_both
      applied before after version
      next newItem position
      hprov hmatch
      hitemId hop
      hitems hrecords hcount
      hunique
      hdeletionFreshNew
      hnoTargetNew

  simpa [next, hitemId] using hresult

/--
The corresponding applyNewEvent result follows by
unfolding its insertion branch.

This is the executable operation called by replayOneEvent.
-/
theorem applyNewEvent_insertion_preserves_invariants
    (applied : EventGraph)
    (before after : MergeState)
    (version : List EventId)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hprov :
      InsertionItemProvenance applied before)
    (hmatch :
      PrepareStateMatchesVersion before version)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ id)
    (hdeletionFresh :
      ∀ record, record ∈ before.deletions →
        record.deletionId ≠ id)
    (hnoTarget :
      ∀ record, record ∈ before.deletions →
        record.targetId ≠ id)
    (hrun :
      applyNewEvent before
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    InsertionItemProvenance
      (applied ++
        [{ id := id, parents := parents,
           op := .insert index value }]) after ∧
    PrepareStateMatchesVersion after
      (id :: version) := by

  have hinsertion :
      applyNewInsertion before id index value =
        some after := by
    simpa [applyNewEvent] using hrun

  exact applyNewInsertion_preserves_invariants
    applied before after version
    id parents index value
    hprov hmatch hfresh
    hdeletionFresh hnoTarget
    hinsertion

end EgWalker
