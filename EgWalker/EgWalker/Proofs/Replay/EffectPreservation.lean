import EgWalker.Proofs.Basic.EventIdLemmas
import EgWalker.Proofs.Replay.EffectAndIdentity

/-!
# EffectPreservation

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section M: Local record agreement
-- ============================================================

def MatchingRecordsAgree (items : MergeItems) : Prop :=
  ∀ (x y : MergeItem),
    x ∈ items →
    y ∈ items →
    x.id = y.id →
    (x.value = y.value ∧
     x.effectVisible = y.effectVisible)

/--
Unique insertion IDs imply that records with matching
IDs in the document agree on value and effect visibility.
-/
theorem unique_ids_imply_matching_agreement
    (items : MergeItems)
    (hunique : UniqueMergeIds items) :
    MatchingRecordsAgree items := by
  intro x y hx hy hid
  have hnodup : (items.map MergeItem.id).Nodup := hunique
  have hxid : x.id ∈ items.map MergeItem.id := by
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hyid : y.id ∈ items.map MergeItem.id := by
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  have hxy : x = y := by
    induction items with
    | nil =>
        cases hx
    | cons head rest ih =>
        simp only [List.mem_cons] at hx hy
        simp only [List.map_cons] at hnodup
        cases hx with
        | inl h =>
            subst x
            cases hy with
            | inl h =>
                subst y
                rfl
            | inr hy =>
                have hnot := unique_merge_ids_head_not_in_tail
                  head rest (by
                    exact hnodup)
                have hmem : head.id ∈ rest.map MergeItem.id :=
                  List.mem_map.mpr ⟨y, hy, hid.symm⟩
                exact False.elim (hnot hmem)
        | inr hx =>
            cases hy with
            | inl h =>
                subst y
                have hnot := unique_merge_ids_head_not_in_tail
                  head rest (by
                    exact hnodup)
                have hmem : head.id ∈ rest.map MergeItem.id :=
                  List.mem_map.mpr ⟨x, hx, hid⟩
                exact False.elim (hnot hmem)
            | inr hy =>
            exact ih
              hnodup.tail
              hx
              hy
              hnodup.tail
              (List.mem_map.mpr ⟨x, hx, rfl⟩)
              (List.mem_map.mpr ⟨y, hy, rfl⟩)

  subst y
  exact ⟨rfl, rfl⟩


theorem retreatAppliedEvent_preserves_effectText
    (hInsert : ∀ (items after : MergeItems)
      (id : EventId),
      retreatInsertion items id = some after →
      effectText after = effectText items)
    (hDelete : ∀ (state after : MergeState)
      (id : EventId),
      retreatRecordedDeletion state id = some after →
      effectText after.items = effectText state.items)
    (state after : MergeState)
    (event : Event)
    (hretreat :
      retreatAppliedEvent state event = some after) :
    effectText after.items = effectText state.items := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases h : retreatInsertion state.items eid with
          | none =>
              simp [retreatAppliedEvent, h] at hretreat
          | some items =>
              simp [retreatAppliedEvent, h] at hretreat
              cases hretreat
              exact hInsert state.items items eid h
      | delete index =>
          apply hDelete state after eid
          simpa [retreatAppliedEvent] using hretreat

theorem advanceAppliedEvent_preserves_effectText
    (hInsert : ∀ (items after : MergeItems)
      (id : EventId),
      advanceInsertion items id = some after →
      effectText after = effectText items)
    (hDelete : ∀ (state after : MergeState)
      (id : EventId),
      advanceRecordedDeletion state id = some after →
      effectText after.items = effectText state.items)
    (state after : MergeState)
    (event : Event)
    (hadvance :
      advanceAppliedEvent state event = some after) :
    effectText after.items = effectText state.items := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases h : advanceInsertion state.items eid with
          | none =>
              simp [advanceAppliedEvent, h] at hadvance
          | some items =>
              simp [advanceAppliedEvent, h] at hadvance
              cases hadvance
              exact hInsert state.items items eid h
      | delete index =>
          apply hDelete state after eid
          simpa [advanceAppliedEvent] using hadvance


-- ============================================================
-- Section P: Lookup correctness
-- ============================================================

/--
A successful lookup returns a record from the input list.
-/
theorem findMergeItem_returns_member
    (items : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item) :
    item ∈ items := by
  induction items with
  | nil =>
      simp [findMergeItem] at hfind
  | cons head rest ih =>
      by_cases h : (head.id == id) = true
      · have heq : head = item := by
          simpa [findMergeItem, List.find?, h] using hfind
        subst item
        simp
      · have htail :
            findMergeItem rest id = some item := by
          simpa [findMergeItem, List.find?, h] using hfind
        exact List.mem_cons_of_mem head (ih htail)


-- ============================================================
-- Section Q: Local replacement correctness
-- ============================================================

/--
A transformation only needs to preserve the values and
effect visibility of records present in the document.
-/
theorem effectText_map_preserved_local
    (items : MergeItems)
    (f : MergeItem → MergeItem)
    (h : ∀ item, item ∈ items →
      (f item).value = item.value ∧
      (f item).effectVisible = item.effectVisible) :
    effectText (items.map f) = effectText items := by
  induction items with
  | nil =>
      rfl
  | cons head rest ih =>
      have hhead := h head (by simp)
      have hrest : ∀ item, item ∈ rest →
          (f item).value = item.value ∧
          (f item).effectVisible = item.effectVisible := by
        intro item hmem
        exact h item (by simp [hmem])
      have htail := ih hrest
      simp only [effectText] at htail
      simp only [List.map_cons]
      cases hVis : head.effectVisible <;>
        simp [effectText, visibleInEffect,
          hVis, hhead.1, hhead.2, htail]

/--
Replacing an existing record preserves effect text when
matching records in the input document agree with the
replacement's value and effect visibility.
-/
theorem replaceMergeItem_preserves_effectText_local
    (items after : MergeItems)
    (newItem : MergeItem)
    (hreplace :
      replaceMergeItem items newItem = some after)
    (hagree : ∀ item, item ∈ items →
      (item.id == newItem.id) = true →
      (item.value = newItem.value ∧
       item.effectVisible = newItem.effectVisible)) :
    effectText after = effectText items := by
  unfold replaceMergeItem at hreplace
  split at hreplace
  · cases hreplace
    apply effectText_map_preserved_local
    intro item hmem
    by_cases hId : (item.id == newItem.id) = true
    · obtain ⟨hv, he⟩ := hagree item hmem hId
      simp [hId, hv, he]
    · simp [hId]
  · simp at hreplace


-- ============================================================
-- Section R: Unique IDs and prepare-state replacement
-- ============================================================

/--
Successful lookup identifies the unique record with the
requested ID, provided insertion IDs are unique.
-/
theorem findMergeItem_unique_agreement
    (items : MergeItems)
    (id : EventId)
    (found : MergeItem)
    (hunique : UniqueMergeIds items)
    (hfind : findMergeItem items id = some found)
    (x : MergeItem)
    (hx : x ∈ items)
    (hId : x.id = found.id) :
    x.value = found.value ∧
    x.effectVisible = found.effectVisible := by
  have hfound : found ∈ items :=
    findMergeItem_returns_member items id found hfind
  exact
    (unique_ids_imply_matching_agreement items hunique)
      x found hx hfound hId

/--
A prepare-count update preserves the effect document
whenever it is performed by the replacement function
using a matching existing record.
-/
theorem replaceMergeItem_prepare_update_preserves_effectText
    (items after : MergeItems)
    (item : MergeItem)
    (count : Nat)
    (hreplace :
      replaceMergeItem items
        { item with prepareCount := count } = some after)
    (hagree : ∀ x, x ∈ items →
      (x.id == item.id) = true →
      (x.value = item.value ∧
       x.effectVisible = item.effectVisible)) :
    effectText after = effectText items := by
  apply replaceMergeItem_preserves_effectText_local
    items after
    { item with prepareCount := count }
    hreplace
  intro x hx hid
  exact hagree x hx hid


-- ============================================================
-- Section S: Preservation of unique insertion IDs
-- ============================================================

/--
If two merge states have the same insertion ID sequence,
uniqueness of IDs transfers from one to the other.
-/
theorem same_ids_preserve_unique
    (before after : MergeItems)
    (hunique : UniqueMergeIds before)
    (hids :
      before.map MergeItem.id =
      after.map MergeItem.id) :
    UniqueMergeIds after := by
  unfold UniqueMergeIds at hunique ⊢
  rw [← hids]
  exact hunique

/--
Any transformation that preserves each record's ID
also preserves uniqueness of insertion IDs.
-/
theorem identity_preserving_map_preserves_unique
    (items : MergeItems)
    (f : MergeItem → MergeItem)
    (hunique : UniqueMergeIds items)
    (hidentity : ∀ item, item ∈ items →
      (f item).id = item.id) :
    UniqueMergeIds (items.map f) := by
  apply same_ids_preserve_unique
    items (items.map f) hunique
  simp only [List.map_map]
  apply List.map_congr_left
  intro item hmem
  exact (hidentity item hmem).symm

/--
Updating prepare counts with an arbitrary function
preserves unique insertion IDs.
-/
theorem arbitrary_prepare_updates_preserve_unique
    (items : MergeItems)
    (f : MergeItem → Nat)
    (hunique : UniqueMergeIds items) :
    UniqueMergeIds
      (items.map (fun item =>
        { item with prepareCount := f item })) :=
  unique_merge_ids_prepare_update items f hunique


-- ============================================================
-- Section T: Uniqueness across transition sequences
-- ============================================================

/--
If each successful transition preserves unique insertion
IDs, then any successful sequence of transitions does too.
-/
theorem foldlM_preserves_unique_merge_ids
    (events : List Event)
    (step : MergeState → Event → Option MergeState)
    (hstep : ∀ (s t : MergeState) (e : Event),
      UniqueMergeIds s.items →
      step s e = some t →
      UniqueMergeIds t.items)
    (start finish : MergeState)
    (hunique : UniqueMergeIds start.items)
    (hrun : events.foldlM step start = some finish) :
    UniqueMergeIds finish.items := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hunique
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hfirst : step start event with
      | none =>
          simp [hfirst] at hrun
      | some middle =>
          have hmiddle : UniqueMergeIds middle.items :=
            hstep start middle event hunique hfirst
          have hrest :
              rest.foldlM step middle = some finish := by
            simpa [hfirst] using hrun
          exact ih middle hmiddle hrest

/--
A successful prepare-version change preserves unique
insertion IDs when its retreat and advance transitions
preserve uniqueness.
-/
theorem changePrepareVersion_preserves_unique_ids
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueMergeIds state.items)
    (hretreat : ∀ (s t : MergeState) (e : Event),
      UniqueMergeIds s.items →
      retreatAppliedEvent s e = some t →
      UniqueMergeIds t.items)
    (hadvance : ∀ (s t : MergeState) (e : Event),
      UniqueMergeIds s.items →
      advanceAppliedEvent s e = some t →
      UniqueMergeIds t.items)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    UniqueMergeIds after.items := by
  unfold changePrepareVersion at hchange
  simp only [Option.bind_eq_bind] at hchange
  cases hmiddle :
      (eventsToRetreat applied oldVersion newVersion).foldlM
        retreatAppliedEvent state with
  | none =>
      simp [hmiddle] at hchange
  | some middle =>
      have hmidUnique : UniqueMergeIds middle.items :=
        foldlM_preserves_unique_merge_ids
          (eventsToRetreat applied oldVersion newVersion)
          retreatAppliedEvent hretreat
          state middle hunique hmiddle
      have hadvanceRun :
          (eventsToAdvance applied oldVersion newVersion).foldlM
            advanceAppliedEvent middle = some after := by
        simpa [hmiddle] using hchange
      exact foldlM_preserves_unique_merge_ids
        (eventsToAdvance applied oldVersion newVersion)
        advanceAppliedEvent hadvance
        middle after hmidUnique hadvanceRun


-- ============================================================
-- Section U: Actual replacement preserves insertion IDs
-- ============================================================

/--
Replacing an existing record does not change the sequence
of insertion IDs.
-/

theorem replaceMergeItem_preserves_ids
    (items after : MergeItems)
    (newItem : MergeItem)
    (hreplace :
      replaceMergeItem items newItem = some after) :
    after.map MergeItem.id = items.map MergeItem.id := by
  unfold replaceMergeItem at hreplace
  split at hreplace
  · cases hreplace
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro item hmem
    by_cases hId : (item.id == newItem.id) = true
    · have hid : item.id = newItem.id :=
        eventId_beq_implies_eq item.id newItem.id hId
      rw [ite_eq_left hId]
      exact hid.symm
    · rw [ite_eq_right hId]
  · simp at hreplace

/--
Replacement preserves uniqueness, regardless of the
prepare-count or visibility changes made to the record.
-/
theorem replaceMergeItem_preserves_unique_ids
    (items after : MergeItems)
    (newItem : MergeItem)
    (hunique : UniqueMergeIds items)
    (hreplace :
      replaceMergeItem items newItem = some after) :
    UniqueMergeIds after := by
  apply same_ids_preserve_unique items after hunique
  exact (replaceMergeItem_preserves_ids
    items after newItem hreplace).symm


-- ============================================================
-- Section V: Actual prepare-state operation correctness
-- ============================================================

/--
Updating the prepare count of an existing record preserves
both effect text and unique insertion IDs.
-/
theorem prepareReplacement_correct
    (items after : MergeItems)
    (item : MergeItem)
    (count : Nat)
    (hunique : UniqueMergeIds items)
    (hmem : item ∈ items)
    (hreplace :
      replaceMergeItem items
        { item with prepareCount := count } = some after) :
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  constructor
  · apply replaceMergeItem_prepare_update_preserves_effectText
      items after item count hreplace
    intro x hx hid


    have heq : x.id = item.id :=
      eventId_beq_implies_eq x.id item.id hid


    exact
      (unique_ids_imply_matching_agreement items hunique)
        x item hx hmem heq
  · exact replaceMergeItem_preserves_unique_ids
      items after
      { item with prepareCount := count }
      hunique hreplace

/--
Successful insertion retreat preserves effect text and
unique IDs for every well-formed merge state.
-/
theorem retreatInsertion_correct_unique
    (items after : MergeItems)
    (id : EventId)
    (hunique : UniqueMergeIds items)
    (hretreat : retreatInsertion items id = some after) :
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  unfold retreatInsertion at hretreat
  cases hfind : findMergeItem items id with
  | none =>
      simp [hfind] at hretreat
  | some item =>
      simp [hfind] at hretreat
      have hmem :=
        findMergeItem_returns_member items id item hfind
      exact prepareReplacement_correct
        items after item 0 hunique hmem hretreat.2

/--
Successful insertion advance preserves effect text and
unique IDs for every well-formed merge state.
-/
theorem advanceInsertion_correct_unique
    (items after : MergeItems)
    (id : EventId)
    (hunique : UniqueMergeIds items)
    (hadvance : advanceInsertion items id = some after) :
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  unfold advanceInsertion at hadvance
  cases hfind : findMergeItem items id with
  | none =>
      simp [hfind] at hadvance
  | some item =>
      simp [hfind] at hadvance
      have hmem :=
        findMergeItem_returns_member items id item hfind
      exact prepareReplacement_correct
        items after item 1 hunique hmem hadvance.2

/--
Successful deletion retreat preserves effect text and
unique IDs for every well-formed merge state.
-/
theorem retreatDeletion_correct_unique
    (items after : MergeItems)
    (target : EventId)
    (hunique : UniqueMergeIds items)
    (hretreat : retreatDeletion items target = some after) :
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  unfold retreatDeletion at hretreat
  cases hfind : findMergeItem items target with
  | none =>
      simp [hfind] at hretreat
  | some item =>
      simp [hfind] at hretreat
      have hmem :=
        findMergeItem_returns_member items target item hfind
      exact prepareReplacement_correct
        items after item (item.prepareCount - 1)
        hunique hmem hretreat.2

/--
Successful deletion advance preserves effect text and
unique IDs for every well-formed merge state.
-/
theorem advanceDeletion_correct_unique
    (items after : MergeItems)
    (target : EventId)
    (hunique : UniqueMergeIds items)
    (hadvance : advanceDeletion items target = some after) :
    effectText after = effectText items ∧
    UniqueMergeIds after := by
  unfold advanceDeletion at hadvance
  cases hfind : findMergeItem items target with
  | none =>
      simp [hfind] at hadvance
  | some item =>
      simp [hfind] at hadvance
      have hmem :=
        findMergeItem_returns_member items target item hfind
      exact prepareReplacement_correct
        items after item (item.prepareCount + 1)
        hunique hmem hadvance.2


-- ============================================================
-- Section W: Recorded deletion and event-level correctness
-- ============================================================

/--
Retreating a recorded deletion preserves both effect text
and uniqueness of insertion IDs.
-/
theorem retreatRecordedDeletion_correct_unique
    (state after : MergeState)
    (id : EventId)
    (hunique : UniqueMergeIds state.items)
    (hretreat :
      retreatRecordedDeletion state id = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  unfold retreatRecordedDeletion at hretreat
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [htarget] at hretreat
  | some target =>
      simp [htarget] at hretreat
      cases hitems : retreatDeletion state.items target with
      | none =>
          simp [hitems] at hretreat
      | some items =>
          simp [hitems] at hretreat
          cases hretreat
          exact retreatDeletion_correct_unique
            state.items items target hunique hitems

/--
Advancing a recorded deletion preserves both effect text
and uniqueness of insertion IDs.
-/
theorem advanceRecordedDeletion_correct_unique
    (state after : MergeState)
    (id : EventId)
    (hunique : UniqueMergeIds state.items)
    (hadvance :
      advanceRecordedDeletion state id = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  unfold advanceRecordedDeletion at hadvance
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [htarget] at hadvance
  | some target =>
      simp [htarget] at hadvance
      cases hitems : advanceDeletion state.items target with
      | none =>
          simp [hitems] at hadvance
      | some items =>
          simp [hitems] at hadvance
          cases hadvance
          exact advanceDeletion_correct_unique
            state.items items target hunique hitems

/--
Retreating an applied event preserves the effect document
and uniqueness of insertion IDs.
-/
theorem retreatAppliedEvent_correct_unique
    (state after : MergeState)
    (event : Event)
    (hunique : UniqueMergeIds state.items)
    (hretreat :
      retreatAppliedEvent state event = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases hitems : retreatInsertion state.items eid with
          | none =>
              simp [retreatAppliedEvent, hitems] at hretreat
          | some items =>
              simp [retreatAppliedEvent, hitems] at hretreat
              cases hretreat
              exact retreatInsertion_correct_unique
                state.items items eid hunique hitems
      | delete index =>
          apply retreatRecordedDeletion_correct_unique
            state after eid hunique
          simpa [retreatAppliedEvent] using hretreat

/--
Advancing an applied event preserves the effect document
and uniqueness of insertion IDs.
-/
theorem advanceAppliedEvent_correct_unique
    (state after : MergeState)
    (event : Event)
    (hunique : UniqueMergeIds state.items)
    (hadvance :
      advanceAppliedEvent state event = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          cases hitems : advanceInsertion state.items eid with
          | none =>
              simp [advanceAppliedEvent, hitems] at hadvance
          | some items =>
              simp [advanceAppliedEvent, hitems] at hadvance
              cases hadvance
              exact advanceInsertion_correct_unique
                state.items items eid hunique hitems
      | delete index =>
          apply advanceRecordedDeletion_correct_unique
            state after eid hunique
          simpa [advanceAppliedEvent] using hadvance


-- ============================================================
-- Section X: Complete prepare-version transition correctness
-- ============================================================

/--
A successful sequence of transitions preserves effect text
and unique insertion IDs if each individual transition
preserves both properties from a unique-ID state.
-/
theorem foldlM_preserves_effect_and_unique
    (events : List Event)
    (step : MergeState → Event → Option MergeState)
    (hstep : ∀ (s t : MergeState) (e : Event),
      UniqueMergeIds s.items →
      step s e = some t →
      effectText t.items = effectText s.items ∧
      UniqueMergeIds t.items)
    (start finish : MergeState)
    (hunique : UniqueMergeIds start.items)
    (hrun : events.foldlM step start = some finish) :
    effectText finish.items = effectText start.items ∧
    UniqueMergeIds finish.items := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact ⟨rfl, hunique⟩
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hfirst : step start event with
      | none =>
          simp [hfirst] at hrun
      | some middle =>
          have hmiddle :=
            hstep start middle event hunique hfirst
          have hrest :
              rest.foldlM step middle = some finish := by
            simpa [hfirst] using hrun
          have hfinish := ih middle hmiddle.2 hrest
          constructor
          · calc
              effectText finish.items =
                  effectText middle.items := hfinish.1
              _ = effectText start.items := hmiddle.1
          · exact hfinish.2

/--
Changing the prepare version preserves the effect document
and unique IDs, assuming only that the starting merge state
has unique insertion IDs.
-/
theorem changePrepareVersion_correct_unique
    (state after : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueMergeIds state.items)
    (hchange :
      changePrepareVersion state applied
        oldVersion newVersion = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  unfold changePrepareVersion at hchange
  simp only [Option.bind_eq_bind] at hchange
  cases hmiddle :
      (eventsToRetreat applied oldVersion newVersion).foldlM
        retreatAppliedEvent state with
  | none =>
      simp [hmiddle] at hchange
  | some middle =>
      have hretreat :=
        foldlM_preserves_effect_and_unique
          (eventsToRetreat applied oldVersion newVersion)
          retreatAppliedEvent
          retreatAppliedEvent_correct_unique
          state middle hunique hmiddle
      have hadvanceRun :
          (eventsToAdvance applied oldVersion newVersion).foldlM
            advanceAppliedEvent middle = some after := by
        simpa [hmiddle] using hchange
      have hadvance :=
        foldlM_preserves_effect_and_unique
          (eventsToAdvance applied oldVersion newVersion)
          advanceAppliedEvent
          advanceAppliedEvent_correct_unique
          middle after hretreat.2 hadvanceRun
      constructor
      · calc
          effectText after.items =
              effectText middle.items := hadvance.1
          _ = effectText state.items := hretreat.1
      · exact hadvance.2


-- ============================================================
-- Section Y: Event preparation correctness
-- ============================================================

/--
Successfully preparing for the next event preserves the
effect document and unique insertion IDs, assuming only
that the initial merge state has unique IDs.
-/
theorem prepareForEvent_correct_unique
    (state after : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hunique : UniqueMergeIds state.items)
    (hprepare :
      prepareForEvent state fullGraph applied
        currentVersion next = some after) :
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  unfold prepareForEvent at hprepare
  dsimp at hprepare
  by_cases hvalid :
      (parentVersionIds fullGraph next).all
        (fun id => applied.any (fun e => e.id == id)) = true
  · simp [hvalid] at hprepare
    exact changePrepareVersion_correct_unique
      state after applied currentVersion
      (parentVersionIds fullGraph next)
      hunique hprepare
  · simp [hvalid] at hprepare

end EgWalker
