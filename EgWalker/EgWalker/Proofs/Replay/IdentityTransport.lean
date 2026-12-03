import EgWalker.Proofs.Replay.TargetValidity

/-!
# IdentityTransport

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Transport through unchanged insertion identities

Prepare transitions change counters and visibility,
but do not change which insertion IDs are allocated.

These lemmas let us transfer provenance and deletion
target validity across such updates.

No sorry statements or new axioms.
-/

theorem item_id_mem_of_map_ids
    (items : MergeItems)
    (id : EventId)
    (hmem : id ∈ items.map MergeItem.id) :
    ∃ item, item ∈ items ∧ item.id = id := by
  obtain ⟨item, hitem, hid⟩ :=
    List.mem_map.mp hmem
  exact ⟨item, hitem, hid⟩

theorem item_id_mem_map
    (items : MergeItems)
    (item : MergeItem)
    (hmem : item ∈ items) :
    item.id ∈ items.map MergeItem.id := by
  exact List.mem_map.mpr ⟨item, hmem, rfl⟩

theorem same_item_ids_find_origin
    (before after : MergeItems)
    (item : MergeItem)
    (hids :
      after.map MergeItem.id =
        before.map MergeItem.id)
    (hmem : item ∈ after) :
    ∃ oldItem, oldItem ∈ before ∧
      oldItem.id = item.id := by
  have hidmem :
      item.id ∈ after.map MergeItem.id :=
    item_id_mem_map after item hmem
  rw [hids] at hidmem
  exact item_id_mem_of_map_ids
    before item.id hidmem

theorem same_item_ids_find_new
    (before after : MergeItems)
    (item : MergeItem)
    (hids :
      after.map MergeItem.id =
        before.map MergeItem.id)
    (hmem : item ∈ before) :
    ∃ newItem, newItem ∈ after ∧
      newItem.id = item.id := by
  have hidmem :
      item.id ∈ before.map MergeItem.id :=
    item_id_mem_map before item hmem
  rw [← hids] at hidmem
  exact item_id_mem_of_map_ids
    after item.id hidmem


/-!
# Provenance and target validity under identity-preserving updates

If an operation preserves the list of insertion IDs,
it preserves insertion-item provenance.

If it also preserves deletion records, it preserves
deletion-target validity.

No sorry statements or new axioms.
-/

theorem insertion_provenance_of_same_ids
    (applied : EventGraph)
    (before after : MergeState)
    (hprov :
      InsertionItemProvenance applied before)
    (hids :
      after.items.map MergeItem.id =
        before.items.map MergeItem.id) :
    InsertionItemProvenance applied after := by
  intro item hitem
  obtain ⟨oldItem, hold, hid⟩ :=
    same_item_ids_find_origin
      before.items after.items item hids hitem
  obtain ⟨event, hevent, heq, hop⟩ :=
    hprov oldItem hold
  exact ⟨event, hevent, heq.trans hid, hop⟩

theorem deletion_targets_of_same_ids
    (before after : MergeState)
    (hvalid : DeletionTargetsAllocated before)
    (hids :
      after.items.map MergeItem.id =
        before.items.map MergeItem.id)
    (hrecords :
      after.deletions = before.deletions) :
    DeletionTargetsAllocated after := by
  intro record hrecord
  have hold : record ∈ before.deletions := by
    rw [← hrecords]
    exact hrecord
  obtain ⟨item, hitem, hid⟩ :=
    hvalid record hold
  obtain ⟨newItem, hnew, hnewid⟩ :=
    same_item_ids_find_new
      before.items after.items item hids hitem
  exact ⟨newItem, hnew, hnewid.trans hid⟩

theorem both_invariants_of_same_ids
    (applied : EventGraph)
    (before after : MergeState)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hids :
      after.items.map MergeItem.id =
        before.items.map MergeItem.id)
    (hrecords :
      after.deletions = before.deletions) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by
  constructor
  · exact insertion_provenance_of_same_ids
      applied before after hprov hids
  · exact deletion_targets_of_same_ids
      before after hvalid hids hrecords

theorem replacement_preserves_item_provenance
    (applied : EventGraph)
    (before after : MergeState)
    (newItem : MergeItem)
    (hprov :
      InsertionItemProvenance applied before)
    (hreplace :
      replaceMergeItem before.items newItem =
        some after.items) :
    InsertionItemProvenance applied after := by
  apply insertion_provenance_of_same_ids
    applied before after hprov
  exact replaceMergeItem_preserves_ids
    before.items after.items newItem hreplace

theorem replacement_preserves_target_validity
    (before after : MergeState)
    (newItem : MergeItem)
    (hvalid : DeletionTargetsAllocated before)
    (hreplace :
      replaceMergeItem before.items newItem =
        some after.items)
    (hrecords :
      after.deletions = before.deletions) :
    DeletionTargetsAllocated after := by
  apply deletion_targets_of_same_ids
    before after hvalid
  · exact replaceMergeItem_preserves_ids
      before.items after.items newItem hreplace
  · exact hrecords


/-!
# Insertion retreat and advance preserve insertion IDs

Retreat and advance modify the prepare count of an
existing insertion item, but never change its ID.

No sorry statements or new axioms.
-/

theorem retreatInsertion_same_ids
    (items after : MergeItems)
    (id : EventId)
    (hrun :
      retreatInsertion items id = some after) :
    after.map MergeItem.id =
      items.map MergeItem.id := by

  cases hfind : findMergeItem items id with

  | none =>
      simp [retreatInsertion, hfind] at hrun

  | some item =>
      simp [retreatInsertion, hfind] at hrun

      have hreplace :
          replaceMergeItem items
            { item with prepareCount := 0 } =
              some after :=
        hrun.2

      exact replaceMergeItem_preserves_ids
        items after
        { item with prepareCount := 0 }
        hreplace


theorem advanceInsertion_same_ids
    (items after : MergeItems)
    (id : EventId)
    (hrun :
      advanceInsertion items id = some after) :
    after.map MergeItem.id =
      items.map MergeItem.id := by

  cases hfind : findMergeItem items id with

  | none =>
      simp [advanceInsertion, hfind] at hrun

  | some item =>
      simp [advanceInsertion, hfind] at hrun

      have hreplace :
          replaceMergeItem items
            { item with prepareCount := 1 } =
              some after :=
        hrun.2

      exact replaceMergeItem_preserves_ids
        items after
        { item with prepareCount := 1 }
        hreplace


/-!
# Recorded deletion retreat and advance preserve item IDs

Both operations modify the prepare count of an
existing target item without changing its identity.

No sorry statements or new axioms.
-/

theorem retreatDeletion_same_ids
    (items after : MergeItems)
    (target : EventId)
    (hrun :
      retreatDeletion items target = some after) :
    after.map MergeItem.id =
      items.map MergeItem.id := by

  cases hfind : findMergeItem items target with

  | none =>
      simp [retreatDeletion, hfind] at hrun

  | some item =>
      simp [retreatDeletion, hfind] at hrun

      have hreplace :
          replaceMergeItem items
            { item with
              prepareCount := item.prepareCount - 1 } =
              some after :=
        hrun.2

      exact replaceMergeItem_preserves_ids
        items after
        { item with
          prepareCount := item.prepareCount - 1 }
        hreplace


theorem advanceDeletion_same_ids
    (items after : MergeItems)
    (target : EventId)
    (hrun :
      advanceDeletion items target = some after) :
    after.map MergeItem.id =
      items.map MergeItem.id := by

  cases hfind : findMergeItem items target with

  | none =>
      simp [advanceDeletion, hfind] at hrun

  | some item =>
      simp [advanceDeletion, hfind] at hrun

      have hreplace :
          replaceMergeItem items
            { item with
              prepareCount := item.prepareCount + 1 } =
              some after :=
        hrun.2

      exact replaceMergeItem_preserves_ids
        items after
        { item with
          prepareCount := item.prepareCount + 1 }
        hreplace


/-!
# Invariants across executable retreat and advance

Combine the primitive item-ID preservation results
with the existing deletion-record preservation lemmas.

This proves both insertion-item provenance and
deletion-target validity survive an executable
retreat or advance operation.

No sorry statements or new axioms.
-/

theorem retreatRecordedDeletion_same_ids
    (before after : MergeState)
    (id : EventId)
    (hrun :
      retreatRecordedDeletion before id =
        some after) :
    after.items.map MergeItem.id =
      before.items.map MergeItem.id := by
  unfold retreatRecordedDeletion at hrun
  cases htarget :
      recordedDeletionTarget before id with
  | none =>
      simp [htarget] at hrun
  | some target =>
      cases hitems :
          retreatDeletion before.items target with
      | none =>
          simp [htarget, hitems] at hrun
      | some items =>
          simp [htarget, hitems] at hrun
          cases hrun
          exact retreatDeletion_same_ids
            before.items items target hitems

theorem advanceRecordedDeletion_same_ids
    (before after : MergeState)
    (id : EventId)
    (hrun :
      advanceRecordedDeletion before id =
        some after) :
    after.items.map MergeItem.id =
      before.items.map MergeItem.id := by
  unfold advanceRecordedDeletion at hrun
  cases htarget :
      recordedDeletionTarget before id with
  | none =>
      simp [htarget] at hrun
  | some target =>
      cases hitems :
          advanceDeletion before.items target with
      | none =>
          simp [htarget, hitems] at hrun
      | some items =>
          simp [htarget, hitems] at hrun
          cases hrun
          exact advanceDeletion_same_ids
            before.items items target hitems

theorem retreatAppliedEvent_same_ids
    (before after : MergeState)
    (event : Event)
    (hrun :
      retreatAppliedEvent before event =
        some after) :
    after.items.map MergeItem.id =
      before.items.map MergeItem.id := by
  cases event with
  | mk id parents op =>
      cases op with
      | insert index value =>
          cases hitems :
              retreatInsertion before.items id with
          | none =>
              simp [retreatAppliedEvent, hitems] at hrun
          | some items =>
              simp [retreatAppliedEvent, hitems] at hrun
              cases hrun
              exact retreatInsertion_same_ids
                before.items items id hitems
      | delete index =>
          apply retreatRecordedDeletion_same_ids
            before after id
          simpa [retreatAppliedEvent] using hrun

theorem advanceAppliedEvent_same_ids
    (before after : MergeState)
    (event : Event)
    (hrun :
      advanceAppliedEvent before event =
        some after) :
    after.items.map MergeItem.id =
      before.items.map MergeItem.id := by
  cases event with
  | mk id parents op =>
      cases op with
      | insert index value =>
          cases hitems :
              advanceInsertion before.items id with
          | none =>
              simp [advanceAppliedEvent, hitems] at hrun
          | some items =>
              simp [advanceAppliedEvent, hitems] at hrun
              cases hrun
              exact advanceInsertion_same_ids
                before.items items id hitems
      | delete index =>
          apply advanceRecordedDeletion_same_ids
            before after id
          simpa [advanceAppliedEvent] using hrun

theorem retreatAppliedEvent_preserves_provenance_and_targets
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      retreatAppliedEvent before event =
        some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by
  apply both_invariants_of_same_ids
    applied before after hprov hvalid
  · exact retreatAppliedEvent_same_ids
      before after event hrun
  · exact retreatAppliedEvent_preserves_records
      before after event hrun

theorem advanceAppliedEvent_preserves_provenance_and_targets
    (applied : EventGraph)
    (before after : MergeState)
    (event : Event)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      advanceAppliedEvent before event =
        some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by
  apply both_invariants_of_same_ids
    applied before after hprov hvalid
  · exact advanceAppliedEvent_same_ids
      before after event hrun
  · exact advanceAppliedEvent_preserves_records
      before after event hrun


/-!
# Provenance through retreat sequences

A successful sequence of retreat operations preserves:
1. insertion-item provenance;
2. deletion-target validity.

This applies to any event list, independently of
the scheduler's choice of retreat events.

No sorry declarations or new axioms.
-/

theorem retreatFold_preserves_provenance_and_targets
    (applied events : EventGraph)
    (before after : MergeState)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      events.foldlM
        (fun state event =>
          retreatAppliedEvent state event)
        before = some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by

  let property : MergeState → Prop :=
    fun state =>
      InsertionItemProvenance applied state ∧
      DeletionTargetsAllocated state

  have hstep :
      ∀ (s t : MergeState) (e : Event),
        property s →
        retreatAppliedEvent s e = some t →
        property t := by
    intro s t e hs hrunStep
    exact
      retreatAppliedEvent_preserves_provenance_and_targets
        applied s t e hs.1 hs.2 hrunStep

  have hstart : property before :=
    ⟨hprov, hvalid⟩

  exact foldlM_preserves_property
    events
    (fun state event =>
      retreatAppliedEvent state event)
    property hstep before after hstart hrun


/-!
# Provenance through advance sequences

Every successful advance preserves the insertion
identities and deletion records.

Therefore a successful fold of advance operations
preserves both provenance and target validity.

No sorry declarations or new axioms.
-/

theorem advanceFold_preserves_provenance_and_targets
    (applied events : EventGraph)
    (before after : MergeState)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      events.foldlM
        (fun state event =>
          advanceAppliedEvent state event)
        before = some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by

  let property : MergeState → Prop :=
    fun state =>
      InsertionItemProvenance applied state ∧
      DeletionTargetsAllocated state

  have hstep :
      ∀ (s t : MergeState) (e : Event),
        property s →
        advanceAppliedEvent s e = some t →
        property t := by
    intro s t e hs hrunStep
    exact
      advanceAppliedEvent_preserves_provenance_and_targets
        applied s t e hs.1 hs.2 hrunStep

  have hstart : property before :=
    ⟨hprov, hvalid⟩

  exact foldlM_preserves_property
    events
    (fun state event =>
      advanceAppliedEvent state event)
    property hstep before after hstart hrun


/-!
# Provenance across a complete prepare-version change

changePrepareVersion first retreats events and
then advances events.

Both folds preserve insertion-item provenance and
deletion-target validity, so their composition does too.

This theorem handles arbitrary successful version
transitions without assuming their event lists are empty.

No sorry declarations or new axioms.
-/

theorem changePrepareVersion_preserves_provenance_and_targets
    (before after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      changePrepareVersion before applied
        oldVersion newVersion = some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by

  unfold changePrepareVersion at hrun

  cases hmiddle :
      (eventsToRetreat applied oldVersion newVersion).foldlM
        (fun state event =>
          retreatAppliedEvent state event)
        before with

  | none =>
      simp [hmiddle] at hrun

  | some middle =>
      have hmid :
          InsertionItemProvenance applied middle ∧
          DeletionTargetsAllocated middle :=
        retreatFold_preserves_provenance_and_targets
          applied
          (eventsToRetreat applied oldVersion newVersion)
          before middle hprov hvalid hmiddle

      have hadvance :
          (eventsToAdvance applied oldVersion newVersion).foldlM
            (fun state event =>
              advanceAppliedEvent state event)
            middle = some after := by
        simpa [hmiddle] using hrun

      exact advanceFold_preserves_provenance_and_targets
        applied
        (eventsToAdvance applied oldVersion newVersion)
        middle after hmid.1 hmid.2 hadvance


/-!
# Provenance across actual event preparation

prepareForEvent validates the target causal version,
then calls changePrepareVersion.

Successful preparation therefore preserves insertion
provenance and deletion-target validity.

No sorry declarations or new axioms.
-/

theorem prepareForEvent_preserves_provenance_and_targets
    (before after : MergeState)
    (graph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      prepareForEvent before graph applied
        currentVersion next = some after) :
    InsertionItemProvenance applied after ∧
    DeletionTargetsAllocated after := by

  unfold prepareForEvent at hrun

  cases havailable :
      (parentVersionIds graph next).all
        (fun id =>
          applied.any (fun e => e.id == id)) with

  | false =>
      simp [havailable] at hrun

  | true =>
      have hchange :
          changePrepareVersion before applied
            currentVersion
            (parentVersionIds graph next) =
              some after := by
        simpa [havailable] using hrun

      exact
        changePrepareVersion_preserves_provenance_and_targets
          before after applied
          currentVersion
          (parentVersionIds graph next)
          hprov hvalid hchange

/--
A prepared state's deletion targets cannot name a fresh
future event, provided the original merge state had
insertion provenance and valid deletion targets.
-/
theorem prepared_targets_exclude_fresh_event
    (before prepared : MergeState)
    (graph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hfresh :
      ∀ prior, prior ∈ applied →
        prior.id ≠ next.id)
    (hrun :
      prepareForEvent before graph applied
        currentVersion next = some prepared) :
    ∀ record, record ∈ prepared.deletions →
      record.targetId ≠ next.id := by

  have hprepared :=
    prepareForEvent_preserves_provenance_and_targets
      before prepared graph applied
      currentVersion next hprov hvalid hrun

  exact valid_deletion_targets_exclude_fresh_id
    applied prepared next hprepared.2
    hprepared.1 hfresh

end EgWalker
