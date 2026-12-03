import EgWalker.Checkout
import EgWalker.Proofs.Replay.EffectPreservation
import EgWalker.StrongListSpec

/-!
# ReplayIdentity

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section AH: New insertion integration invariants
-- ============================================================

/--
A successfully integrated insertion cannot reuse an ID
already present in the merge document.
-/
theorem applyNewInsertion_requires_fresh_id
    (state after : MergeState)
    (id : EventId)
    (index : Nat)
    (value : Char)
    (happly :
      applyNewInsertion state id index value = some after) :
    findMergeItem state.items id = none := by
  cases hfind : findMergeItem state.items id with
  | none =>
      rfl
  | some item =>
      simp [applyNewInsertion, hfind] at happly

/--
Integrating a new insertion does not change the existing
deletion-record table.
-/
theorem applyNewInsertion_preserves_records
    (state after : MergeState)
    (id : EventId)
    (index : Nat)
    (value : Char)
    (happly :
      applyNewInsertion state id index value = some after) :
    after.deletions = state.deletions := by
  cases hfind : findMergeItem state.items id with
  | some item =>
      simp [applyNewInsertion, hfind] at happly
  | none =>
      cases hgap : prepareGapIndex state.items index with
      | none =>
          simp [applyNewInsertion, hfind, hgap] at happly
      | some gap =>
          simp [applyNewInsertion, hfind, hgap] at happly
          cases happly
          rfl

/--
Applying a new insertion event through the event dispatcher
also preserves the deletion-record table.
-/
theorem applyNewEvent_insertion_preserves_records
    (state after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (happly :
      applyNewEvent state
        { id := id, parents := parents,
          op := .insert index value } = some after) :
    after.deletions = state.deletions := by
  apply applyNewInsertion_preserves_records
    state after id index value
  simpa [applyNewEvent] using happly


-- ============================================================
-- Section AI: New insertion preserves unique IDs
-- ============================================================

/--
If an insertion ID cannot be found, it does not occur
among the IDs of the existing merge records.
-/
theorem findMergeItem_none_means_fresh
    (items : MergeItems)
    (id : EventId)
    (hfind : findMergeItem items id = none) :
    id ∉ items.map MergeItem.id := by
  induction items with
  | nil =>
      simp
  | cons head rest ih =>
      by_cases h : (head.id == id) = true
      · simp [findMergeItem, List.find?, h] at hfind
      · have htail :
            findMergeItem rest id = none := by
          simpa [findMergeItem, List.find?, h] using hfind
        have hneq : id ≠ head.id := by
          intro heq
          have hself : (id == id) = true := by
            cases id with
            | mk replica seq =>
                change (replica == replica &&
                  seq == seq) = true
                simp
          have hbad : (id == id) ≠ true := by
            rw [← heq] at h
            exact h
          exact hbad hself
        intro hmem
        simp only [List.map_cons, List.mem_cons] at hmem
        cases hmem with
        | inl heq =>
            exact hneq heq
        | inr hrest =>
            exact ih htail hrest





/--
Successfully integrating a new insertion preserves
unique insertion IDs.
-/
theorem applyNewInsertion_preserves_unique_ids
    (state after : MergeState)
    (id : EventId)
    (index : Nat)
    (value : Char)
    (hunique : UniqueMergeIds state.items)
    (happly :
      applyNewInsertion state id index value = some after) :
    UniqueMergeIds after.items := by
  have hfind :
      findMergeItem state.items id = none :=
    applyNewInsertion_requires_fresh_id
      state after id index value happly

  have hfresh :
      id ∉ state.items.map MergeItem.id :=
    findMergeItem_none_means_fresh
      state.items id hfind

  unfold applyNewInsertion at happly
  simp [hfind] at happly

  cases hgap : prepareGapIndex state.items index with
  | none =>
      simp [hgap] at happly
  | some gap =>
      simp [hgap] at happly
      cases happly
      unfold UniqueMergeIds at hunique ⊢
      rw [map_insertIdx_custom]
      apply nodup_insertIdx_fresh
      · exact hunique
      · exact hfresh


-- ============================================================
-- Section AJ: New event uniqueness preservation
-- ============================================================

/--
Successfully applying a new deletion preserves the
uniqueness of insertion IDs.
-/
theorem applyNewDeletion_preserves_unique_ids
    (state after : MergeState)
    (deletionId : EventId)
    (index : Nat)
    (hunique : UniqueMergeIds state.items)
    (happly :
      applyNewDeletion state deletionId index = some after) :
    UniqueMergeIds after.items := by
  unfold applyNewDeletion at happly

  by_cases hrecord :
      (recordedDeletionTarget state deletionId).isSome = true
  · simp [hrecord] at happly
  · simp [hrecord] at happly

    cases hresolve :
        resolveDeletion state.items deletionId index with
    | none =>
        simp [hresolve] at happly
    | some deletion =>
        simp [hresolve] at happly

        cases hfind :
            findMergeItem state.items deletion.targetId with
        | none =>
            simp [hfind] at happly
        | some item =>
            simp [hfind] at happly

            by_cases hcount : item.prepareCount = 1
            · cases hreplace :
                  replaceMergeItem state.items
                    { item with
                      prepareCount := item.prepareCount + 1,
                      effectVisible := false } with
              | none =>
                  simp only [hcount] at hreplace
                  simp [hcount, hreplace] at happly
              | some items =>
                  simp only [hcount] at hreplace
                  simp [hcount, hreplace] at happly
                  cases happly
                  exact replaceMergeItem_preserves_unique_ids
                    state.items items
                    { item with
                      prepareCount := 1 + 1,
                      effectVisible := false }
                    hunique hreplace
            · simp [hcount] at happly


/--
Successfully applying any new editing event preserves
the uniqueness of insertion IDs.
-/
theorem applyNewEvent_preserves_unique_ids
    (state after : MergeState)
    (event : Event)
    (hunique : UniqueMergeIds state.items)
    (happly :
      applyNewEvent state event = some after) :
    UniqueMergeIds after.items := by
  cases event with
  | mk eid parents op =>
      cases op with
      | insert index value =>
          exact applyNewInsertion_preserves_unique_ids
            state after eid index value hunique
            (by simpa [applyNewEvent] using happly)
      | delete index =>
          exact applyNewDeletion_preserves_unique_ids
            state after eid index hunique
            (by simpa [applyNewEvent] using happly)

-- ============================================================
-- Section AK: Single-event replay uniqueness
-- ============================================================

/--
Successfully replaying one event preserves unique insertion
IDs in the merge state.

The replay consists of:
1. Preparing the state for the event's causal parents.
2. Applying the new event to that prepared state.

Both steps preserve uniqueness.
-/
theorem replayOneEvent_preserves_unique_ids
    (graph : EventGraph)
    (ctx after : ReplayContext)
    (next : Event)
    (hunique : UniqueMergeIds ctx.merge.items)
    (hreplay :
      replayOneEvent graph ctx next = some after) :
    UniqueMergeIds after.merge.items := by
  unfold replayOneEvent at hreplay
  dsimp at hreplay

  cases hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next with
  | none =>
      simp [hprepare] at hreplay
  | some prepared =>
      have hprepared :
          UniqueMergeIds prepared.items :=
        (prepareForEvent_correct_unique
          ctx.merge prepared graph ctx.applied
          ctx.prepareVersion next
          hunique hprepare).2

      cases happly :
          applyNewEvent prepared next with
      | none =>
          simp [hprepare, happly] at hreplay
      | some merged =>
          have hmerged :
              UniqueMergeIds merged.items :=
            applyNewEvent_preserves_unique_ids
              prepared merged next hprepared happly

          simp [hprepare, happly] at hreplay
          cases hreplay
          exact hmerged




-- ============================================================
-- Section AL: General property preservation across a fold
-- ============================================================


-- ============================================================
-- Section AM: Successful replay schedules preserve uniqueness
-- ============================================================

/--
A successful replay of an arbitrary event schedule preserves
unique insertion IDs, provided the starting context has them.

This theorem also applies to successful prefixes of a schedule,
not just to complete graph replay from the empty state.
-/
theorem replaySchedule_preserves_unique_ids
    (graph : EventGraph)
    (schedule : List Event)
    (start finish : ReplayContext)
    (hunique : UniqueMergeIds start.merge.items)
    (hrun :
      schedule.foldlM
        (fun ctx event => replayOneEvent graph ctx event)
        start = some finish) :
    UniqueMergeIds finish.merge.items := by
  exact foldlM_preserves_property
    schedule
    (fun (ctx : ReplayContext) (event : Event) =>
      replayOneEvent graph ctx event)
    (fun ctx => UniqueMergeIds ctx.merge.items)
    (fun ctx nextCtx event hids hstep =>
      replayOneEvent_preserves_unique_ids
        graph ctx nextCtx event hids hstep)
    start finish hunique hrun

/--
Every successful execution of the basic Eg-walker replay engine
returns a state without duplicate insertion IDs.

The empty state has unique IDs, and each successful event step
preserves the invariant.
-/
theorem replayEgWalkerState_preserves_unique_ids
    (graph : EventGraph)
    (after : MergeState)
    (hreplay : replayEgWalkerState graph = some after) :
    UniqueMergeIds after.items := by
  unfold replayEgWalkerState at hreplay
  dsimp at hreplay
  cases hschedule : topologicalEvents graph with
  | none =>
      simp [hschedule] at hreplay
  | some schedule =>
      cases hrun :
          schedule.foldlM
            (fun ctx event => replayOneEvent graph ctx event)
            emptyReplayContext with
      | none =>
          simp [hschedule, hrun] at hreplay
      | some result =>
          have hinitial :
              UniqueMergeIds emptyReplayContext.merge.items := by
            exact empty_unique_merge_ids
          have hresult : UniqueMergeIds result.merge.items :=
            replaySchedule_preserves_unique_ids
              graph schedule emptyReplayContext result
              hinitial hrun
          simp [hschedule, hrun] at hreplay
          cases hreplay
          exact hresult


-- ============================================================
-- Section AN: Causal-version checkout preserves uniqueness
-- ============================================================

/--
Every successful causal-version checkout also returns a merge
state with unique insertion IDs.

Checkout selects a causal subgraph and runs the same replay
engine on it. Therefore the full replay invariant applies
without any new assumptions about the frontier.
-/
theorem replayEgWalkerVersionState_preserves_unique_ids
    (graph : EventGraph)
    (frontier : Frontier)
    (after : MergeState)
    (hreplay :
      replayEgWalkerVersionState graph frontier = some after) :
    UniqueMergeIds after.items := by
  unfold replayEgWalkerVersionState at hreplay
  cases hvalid : topologicalEvents graph with
  | none =>
      simp [hvalid] at hreplay
  | some schedule =>
      cases hhistory : eventsInCausalVersion graph frontier with
      | none =>
          simp [hvalid, hhistory] at hreplay
      | some history =>
          have hstate :
              replayEgWalkerState history = some after := by
            simpa [hvalid, hhistory] using hreplay
          exact replayEgWalkerState_preserves_unique_ids
            history after hstate

-- ============================================================
-- Section AO: Unique insertion identities in tagged output
-- ============================================================

/--
Filtering a merge state's records cannot introduce duplicate insertion IDs.
This holds for any Boolean predicate, including effect visibility.
-/
theorem filter_preserves_unique_merge_ids
    (items : MergeItems)
    (p : MergeItem → Bool)
    (hunique : UniqueMergeIds items) :
    UniqueMergeIds (items.filter p) := by
  induction items with
  | nil =>
      exact empty_unique_merge_ids
  | cons item rest ih =>
      have htail : UniqueMergeIds rest :=
        unique_merge_ids_tail item rest hunique
      have hrest : UniqueMergeIds (rest.filter p) :=
        ih htail
      by_cases hp : p item = true
      · have hnot : item.id ∉ (rest.filter p).map MergeItem.id := by
          intro hmem
          obtain ⟨x, hx, hid⟩ := List.mem_map.mp hmem
          have hxrest : x ∈ rest := (List.mem_filter.mp hx).1
          have hconflict : item.id ∈ rest.map MergeItem.id :=
            List.mem_map.mpr ⟨x, hxrest, hid⟩
          exact (unique_merge_ids_head_not_in_tail
            item rest hunique) hconflict
        have hresult : UniqueMergeIds (item :: rest.filter p) := by
          unfold UniqueMergeIds at hrest ⊢
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hnot, hrest⟩
        simpa [List.filter_cons, hp] using hresult
      · simpa [List.filter_cons, hp] using hrest

/--
The visible tagged document contains no repeated insertion identities
whenever the underlying merge state has unique insertion identities.
-/
theorem effectTaggedDocument_unique_ids
    (items : MergeItems)
    (hunique : UniqueMergeIds items) :
    ((effectTaggedDocument items).map Prod.fst).Nodup := by
  have hfiltered : UniqueMergeIds (items.filter visibleInEffect) :=
    filter_preserves_unique_merge_ids items visibleInEffect hunique
  simpa [effectTaggedDocument, UniqueMergeIds,
    List.map_map, Function.comp_def] using hfiltered

/--
Every tagged character in the effect output comes from an allocated
merge record that is effect-visible, with the same ID and value.
-/
theorem effectTaggedDocument_member_origin
    (items : MergeItems)
    (id : EventId)
    (c : Char)
    (hmem : (id, c) ∈ effectTaggedDocument items) :
    ∃ item ∈ items,
      item.id = id ∧ item.value = c ∧ item.effectVisible = true := by
  unfold effectTaggedDocument at hmem
  obtain ⟨item, hfiltered, hpair⟩ := List.mem_map.mp hmem
  have hsource : item ∈ items := (List.mem_filter.mp hfiltered).1
  have hvisible : item.effectVisible = true := by
    exact (List.mem_filter.mp hfiltered).2
  have hparts : item.id = id ∧ item.value = c :=
    Prod.mk.inj hpair
  exact ⟨item, hsource, hparts.1, hparts.2, hvisible⟩

-- ============================================================
-- Section AP: Observable replay output invariants
-- ============================================================

/--
Removing insertion IDs from the tagged effect document gives exactly
the executable plain-text effect document.
-/
theorem effectTaggedDocument_values_eq_effectText
    (items : MergeItems) :
    (effectTaggedDocument items).map Prod.snd = effectText items := by
  simp [effectTaggedDocument, effectText,
    List.map_map, Function.comp_def]

/--
A successfully replayed tagged document has unique insertion IDs.
This moves the existing internal merge-state theorem to the observable API.
-/
theorem replayEgWalkerTagged_unique_ids
    (graph : EventGraph)
    (tagged : TaggedDocument)
    (hreplay : replayEgWalkerTagged graph = some tagged) :
    (tagged.map Prod.fst).Nodup := by
  cases hstate : replayEgWalkerState graph with
  | none =>
      simp [replayEgWalkerTagged, hstate] at hreplay
  | some state =>
      simp [replayEgWalkerTagged, hstate] at hreplay
      cases hreplay
      exact effectTaggedDocument_unique_ids state.items
        (replayEgWalkerState_preserves_unique_ids graph state hstate)

/--
Whenever both views are requested from the same successful replay,
the plain-text output is the tagged output with IDs removed.
-/
theorem replayEgWalkerTagged_agrees_with_plain
    (graph : EventGraph)
    (tagged : TaggedDocument)
    (hreplay : replayEgWalkerTagged graph = some tagged) :
    replayEgWalker graph = some (tagged.map Prod.snd) := by
  cases hstate : replayEgWalkerState graph with
  | none =>
      simp [replayEgWalkerTagged, hstate] at hreplay
  | some state =>
      simp [replayEgWalkerTagged, hstate] at hreplay
      cases hreplay
      simp [replayEgWalker, hstate,
        effectTaggedDocument_values_eq_effectText]

end EgWalker
