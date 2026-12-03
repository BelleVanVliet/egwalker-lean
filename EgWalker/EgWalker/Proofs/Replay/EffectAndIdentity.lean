import EgWalker.CausalTransitions
import EgWalker.Proofs.Replay.CausalAndDeletion

/-!
# EffectAndIdentity

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section C: Unique insertion identities
-- ============================================================

/--
A merge state has unique insertion identities if no two
character records share the same event ID.
-/
def UniqueMergeIds (items : MergeItems) : Prop :=
  (items.map MergeItem.id).Nodup

/--
The empty document has unique insertion identities.
-/
theorem empty_unique_merge_ids :
    UniqueMergeIds [] := by
  simp [UniqueMergeIds]

/--
A document containing one insertion has unique IDs.
-/
theorem singleton_unique_merge_ids
    (item : MergeItem) :
    UniqueMergeIds [item] := by
  simp [UniqueMergeIds]

/--
If an entire document has unique insertion IDs,
then its remaining records also have unique IDs
after removing the first record.
-/
theorem unique_merge_ids_tail
    (item : MergeItem) (rest : MergeItems)
    (h : UniqueMergeIds (item :: rest)) :
    UniqueMergeIds rest := by
  simp only [UniqueMergeIds, List.map_cons] at h
  exact h.tail


-- ============================================================
-- Section D: Effect-preserving transformations
-- ============================================================

/--
If a transformation preserves every character's value
and effect visibility, applying it to all records
preserves the merged effect document.
-/
theorem effectText_map_preserved
    (items : MergeItems)
    (f : MergeItem → MergeItem)
    (h : ∀ item,
      (f item).value = item.value ∧
      (f item).effectVisible = item.effectVisible) :
    effectText (items.map f) = effectText items := by
  induction items with
  | nil =>
      rfl
  | cons item rest ih =>
      have hValue := (h item).1
      have hVisible := (h item).2
      simp only [effectText] at ih
      simp only [List.map_cons]
      cases hVis : item.effectVisible <;>
        simp [effectText,
          List.map_cons, visibleInEffect,
          hVis, hValue, hVisible, ih]

/--
Updating one selected character's prepare count
is an effect-preserving transformation.
-/
theorem selected_prepare_change_preserves_effect
    (items : MergeItems)
    (target : EventId)
    (count : Nat) :
    effectText
      (items.map (fun item =>
        if item.id == target then
          { item with prepareCount := count }
        else item)) =
    effectText items :=
  update_prepare_at_id_preserves_effectText items target count

-- ============================================================
-- Section E: Replacement correctness
-- ============================================================

/--
Replacing a record preserves the effect document if
the replacement transformation preserves the value
and effect visibility of every affected record.
-/
theorem replaceMergeItem_preserves_effectText
    (items after : MergeItems)
    (newItem : MergeItem)
    (hreplace :
      replaceMergeItem items newItem = some after)
    (hpreserve : ∀ item : MergeItem,
      (if item.id == newItem.id then
        newItem
       else item).value = item.value ∧
      (if item.id == newItem.id then
        newItem
       else item).effectVisible = item.effectVisible) :
    effectText after = effectText items := by
  unfold replaceMergeItem at hreplace
  split at hreplace
  · cases hreplace
    exact effectText_map_preserved items
      (fun item =>
        if item.id == newItem.id then
          newItem
        else item) hpreserve
  · simp at hreplace

/--
A failed replacement never produces a modified document.
-/
theorem replaceMergeItem_failure
    (items : MergeItems)
    (newItem : MergeItem)
    (hmissing :
      (items.any (fun item =>
        item.id == newItem.id)) = false) :
    replaceMergeItem items newItem = none := by
  simp [replaceMergeItem, hmissing]



-- ============================================================
-- Section F: Replacement preserves effect text
-- ============================================================

theorem replaceMergeItem_preserves_matching_effect
    (items after : MergeItems)
    (newItem : MergeItem)
    (hreplace :
      replaceMergeItem items newItem = some after)
    (hmatch : ∀ (item : MergeItem),
      ((item.id == newItem.id) = true) →
      (item.value = newItem.value ∧
       item.effectVisible = newItem.effectVisible)) :
    effectText after = effectText items := by
  apply replaceMergeItem_preserves_effectText
    items after newItem hreplace
  intro item
  cases hId : (item.id == newItem.id) with
  | false =>
      simp
  | true =>
      obtain ⟨hValue, hVisible⟩ := hmatch item hId
      simp [hValue, hVisible]


-- ============================================================
-- Section G: Insertion retreat/advance correctness
-- ============================================================

theorem retreatInsertion_preserves_effectText
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hmatch : ∀ (x : MergeItem),
      ((x.id == item.id) = true) →
      (x.value = item.value ∧
       x.effectVisible = item.effectVisible))
    (hretreat : retreatInsertion items id = some after) :
    effectText after = effectText items := by
  simp [retreatInsertion, hfind] at hretreat
  apply replaceMergeItem_preserves_matching_effect
    items after
    { item with prepareCount := 0 }
    hretreat.2
  intro x hx
  exact hmatch x hx

theorem advanceInsertion_preserves_effectText
    (items after : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item)
    (hmatch : ∀ (x : MergeItem),
      ((x.id == item.id) = true) →
      (x.value = item.value ∧
       x.effectVisible = item.effectVisible))
    (hadvance : advanceInsertion items id = some after) :
    effectText after = effectText items := by
  simp [advanceInsertion, hfind] at hadvance
  apply replaceMergeItem_preserves_matching_effect
    items after
    { item with prepareCount := 1 }
    hadvance.2
  intro x hx
  exact hmatch x hx


-- ============================================================
-- Section H: Unique insertion ID invariants
-- ============================================================

/--
If insertion IDs are unique, the first record's ID
cannot also occur in the remaining records.
-/
theorem unique_merge_ids_head_not_in_tail
    (item : MergeItem)
    (rest : MergeItems)
    (h : UniqueMergeIds (item :: rest)) :
    item.id ∉ rest.map MergeItem.id := by
  change (item.id :: rest.map MergeItem.id).Nodup at h
  simp only [List.nodup_cons] at h
  exact h.1


/--
Changing prepare counts preserves unique insertion IDs.
-/
theorem unique_merge_ids_prepare_update
    (items : MergeItems)
    (f : MergeItem → Nat)
    (h : UniqueMergeIds items) :
    UniqueMergeIds
      (items.map (fun item =>
        { item with prepareCount := f item })) := by
  unfold UniqueMergeIds at h ⊢
  simpa only [List.map_map, Function.comp_def] using h


-- ============================================================
-- Section I: Sequence-level effect preservation
-- ============================================================

/--
If every successful transition preserves effect text,
then a successful fold over any sequence of events
also preserves effect text.
-/
theorem foldlM_preserves_effectText
    (events : List Event)
    (step : MergeState → Event → Option MergeState)
    (hstep : ∀ (s t : MergeState) (e : Event),
      step s e = some t →
      effectText t.items = effectText s.items)
    (start finish : MergeState)
    (hrun : events.foldlM step start = some finish) :
    effectText finish.items = effectText start.items := by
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
              rest.foldlM step middle = some finish := by
            simpa [hfirst] using hrun
          calc
            effectText finish.items =
                effectText middle.items := ih middle hrest
            _ = effectText start.items :=
                hstep start middle event hfirst


-- ============================================================
-- Section J: Prepare-version effect preservation
-- ============================================================

theorem changePrepareVersion_preserves_effectText
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hretreat : ∀ (s t : MergeState) (e : Event),
      retreatAppliedEvent s e = some t →
      effectText t.items = effectText s.items)
    (hadvance : ∀ (s t : MergeState) (e : Event),
      advanceAppliedEvent s e = some t →
      effectText t.items = effectText s.items)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    effectText after.items = effectText state.items := by
  unfold changePrepareVersion at hchange
  simp only [Option.bind_eq_bind] at hchange
  cases hmiddle :
      (eventsToRetreat applied oldVersion newVersion).foldlM
        (fun current event =>
          retreatAppliedEvent current event) state with
  | none =>
      simp [hmiddle] at hchange
  | some middle =>
      have hadvanceRun :
          (eventsToAdvance applied oldVersion newVersion).foldlM
            (fun current event =>
              advanceAppliedEvent current event) middle =
            some after := by
        simpa [hmiddle] using hchange
      calc
        effectText after.items =
            effectText middle.items :=
          foldlM_preserves_effectText
            (eventsToAdvance applied oldVersion newVersion)
            advanceAppliedEvent hadvance
            middle after hadvanceRun
        _ = effectText state.items :=
          foldlM_preserves_effectText
            (eventsToRetreat applied oldVersion newVersion)
            retreatAppliedEvent hretreat
            state middle hmiddle

-- ============================================================
-- Section K: Event preparation preserves effect text
-- ============================================================

theorem prepareForEvent_preserves_effectText
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hretreat : ∀ (s t : MergeState) (e : Event),
      retreatAppliedEvent s e = some t →
      effectText t.items = effectText s.items)
    (hadvance : ∀ (s t : MergeState) (e : Event),
      advanceAppliedEvent s e = some t →
      effectText t.items = effectText s.items)
    (hprepare :
      prepareForEvent state fullGraph applied
        currentVersion next = some after) :
    effectText after.items = effectText state.items := by
  unfold prepareForEvent at hprepare
  dsimp at hprepare
  by_cases hvalid :
      (parentVersionIds fullGraph next).all
        (fun id => applied.any (fun e => e.id == id)) = true
  · simp [hvalid] at hprepare
    exact changePrepareVersion_preserves_effectText
      state after applied currentVersion
      (parentVersionIds fullGraph next)
      hretreat hadvance hprepare
  · simp [hvalid] at hprepare


-- ============================================================
-- Section L: Deletion retreat/advance correctness
-- ============================================================

theorem retreatDeletion_preserves_effectText
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items target = some item)
    (hmatch : ∀ (x : MergeItem),
      ((x.id == item.id) = true) →
      (x.value = item.value ∧
       x.effectVisible = item.effectVisible))
    (hretreat : retreatDeletion items target = some after) :
    effectText after = effectText items := by
  simp [retreatDeletion, hfind] at hretreat
  apply replaceMergeItem_preserves_matching_effect
    items after
    { item with prepareCount := item.prepareCount - 1 }
    hretreat.2
  intro x hx
  exact hmatch x hx

theorem advanceDeletion_preserves_effectText
    (items after : MergeItems)
    (target : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items target = some item)
    (hmatch : ∀ (x : MergeItem),
      ((x.id == item.id) = true) →
      (x.value = item.value ∧
       x.effectVisible = item.effectVisible))
    (hadvance : advanceDeletion items target = some after) :
    effectText after = effectText items := by
  simp [advanceDeletion, hfind] at hadvance
  apply replaceMergeItem_preserves_matching_effect
    items after
    { item with prepareCount := item.prepareCount + 1 }
    hadvance.2
  intro x hx
  exact hmatch x hx

end EgWalker
