import EgWalker.Proofs.Basic.EventIdLemmas
import EgWalker.ReplaySteps

/-!
# The recorded deletion log

A merge state records every applied deletion as a pair (deletion ID, target
ID). `UniqueRecordedDeletionIds` says that no deletion ID occurs twice. Under it,
the executable lookup `recordedDeletionTarget` names a concrete recorded
deletion (`recorded_deletion_lookup_has_witness`), and that record's target is
the target of every record with the same ID
(`recorded_target_coherent_of_unique_ids`).

These facts depend only on the state representation (`ReplaySteps`). They were
previously proved at the start of `AtomicDeletionVersion`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The deletion log contains no two records with the same deletion event ID. -/
def UniqueRecordedDeletionIds (state : MergeState) : Prop :=
  (state.deletions.map RecordedDeletion.deletionId).Nodup

/-- The initial deletion log has distinct event IDs. -/
theorem empty_unique_recorded_deletion_ids :
    UniqueRecordedDeletionIds emptyMergeState := by
  simp [UniqueRecordedDeletionIds, emptyMergeState]

/-- Any state transformation preserving the deletion log preserves its ID uniqueness. -/
theorem unique_recorded_ids_same_records
    (before after : MergeState)
    (hunique : UniqueRecordedDeletionIds before)
    (hrecords : after.deletions = before.deletions) :
    UniqueRecordedDeletionIds after := by
  simpa [UniqueRecordedDeletionIds, hrecords] using hunique

/-- A list with unique deletion IDs cannot contain two different records
    carrying the same deletion ID. -/
private theorem deletion_records_equal_of_id
    (records : List RecordedDeletion)
    (hunique : (records.map RecordedDeletion.deletionId).Nodup)
    (a b : RecordedDeletion)
    (ha : a ∈ records) (hb : b ∈ records)
    (hid : a.deletionId = b.deletionId) : a = b := by
  induction records generalizing a b with
  | nil =>
      cases ha
  | cons head tail ih =>
      have hnot : head.deletionId ∉ tail.map RecordedDeletion.deletionId :=
        (List.nodup_cons.mp hunique).1
      have htail : (tail.map RecordedDeletion.deletionId).Nodup :=
        (List.nodup_cons.mp hunique).2
      rcases List.mem_cons.mp ha with haHead | haTail
      · subst a
        rcases List.mem_cons.mp hb with hbHead | hbTail
        · exact hbHead.symm
        · have hbId : b.deletionId ∈ tail.map RecordedDeletion.deletionId :=
            List.mem_map.mpr ⟨b, hbTail, rfl⟩
          have hbad : head.deletionId ∈ tail.map RecordedDeletion.deletionId := by
            rw [hid]
            exact hbId
          exact False.elim (hnot hbad)
      · rcases List.mem_cons.mp hb with hbHead | hbTail
        · subst b
          have haId : a.deletionId ∈ tail.map RecordedDeletion.deletionId :=
            List.mem_map.mpr ⟨a, haTail, rfl⟩
          have hbad : head.deletionId ∈ tail.map RecordedDeletion.deletionId := by
            rw [← hid]
            exact haId
          exact False.elim (hnot hbad)
        · exact ih htail a b haTail hbTail hid

/-- Looking up a deletion target provides a concrete recorded deletion. -/
private theorem lookup_recorded_deletion_witness
    (records : List RecordedDeletion) (id target : EventId)
    (hlookup :
      (records.find? (fun record => record.deletionId == id)).map
        RecordedDeletion.targetId = some target) :
    ∃ record, record ∈ records ∧
      record.deletionId = id ∧ record.targetId = target := by
  induction records with
  | nil =>
      simp at hlookup
  | cons head tail ih =>
      by_cases hhead : (head.deletionId == id) = true
      · have htarget : head.targetId = target := by
          simpa [List.find?, hhead] using hlookup
        exact ⟨head, List.mem_cons.mpr (Or.inl rfl),
          eventId_beq_implies_eq head.deletionId id hhead, htarget⟩
      · have hheadFalse : (head.deletionId == id) = false := by
          cases hb : (head.deletionId == id) with
          | false => rfl
          | true => exact False.elim (hhead hb)
        have htail :
            (tail.find? (fun record => record.deletionId == id)).map
              RecordedDeletion.targetId = some target := by
          simpa [List.find?, hheadFalse] using hlookup
        obtain ⟨record, hmem, hid, htarget⟩ := ih htail
        exact ⟨record, List.mem_cons.mpr (Or.inr hmem), hid, htarget⟩

/-- With unique deletion IDs, the actual target lookup determines the target
    of *every* record carrying that ID, not merely the first matching record. -/
theorem recorded_target_coherent_of_unique_ids
    (state : MergeState) (id target : EventId)
    (hunique : UniqueRecordedDeletionIds state)
    (hlookup : recordedDeletionTarget state id = some target) :
    ∀ record, record ∈ state.deletions →
      record.deletionId = id → record.targetId = target := by
  have hlookup' :
      (state.deletions.find? (fun record => record.deletionId == id)).map
        RecordedDeletion.targetId = some target := by
    exact hlookup
  obtain ⟨chosen, hchosen, hid, htarget⟩ :=
    lookup_recorded_deletion_witness state.deletions id target hlookup'
  intro record hrecord hrecordId
  have heq : record = chosen :=
    deletion_records_equal_of_id state.deletions hunique
      record chosen hrecord hchosen (hrecordId.trans hid.symm)
  rw [heq]
  exact htarget

/-- A successful target lookup names a concrete recorded deletion. -/
theorem recorded_deletion_lookup_has_witness
    (state : MergeState) (id target : EventId)
    (hlookup : recordedDeletionTarget state id = some target) :
    ∃ record, record ∈ state.deletions ∧
      record.deletionId = id ∧ record.targetId = target := by
  exact lookup_recorded_deletion_witness
    state.deletions id target hlookup

end EgWalker
