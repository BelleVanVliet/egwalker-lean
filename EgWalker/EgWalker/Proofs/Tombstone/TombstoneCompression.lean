import EgWalker.Proofs.Fugue.ScanTree
import EgWalker.Tombstones

/-!
# Tombstone-run compression: commutation layer

Tombstone-run compression removes, at a critical version, every tombstone whose
predecessor in the record list is also a tombstone. Only the first tombstone of
each run is kept (`compressTombstones`).

Removed records are present in every later prepare version (count ≥ 2) and are
invisible. This module proves the first layer of the simulation between basic
replay and compressed replay. Removing records by ID commutes with:

* every single-record prepare operation on a *different* record
  (`retreatInsertion`, `advanceInsertion`, `retreatDeletion`, `advanceDeletion`);
* prepare-index lookup (`insertionAtPrepareIndex`), because removed records are
  prepare-invisible;
* new deletions;
* `insertIdx` at the corresponding position (`filter_insertIdx`).

The insertion scan correspondence and the replay invariants are the next layers
(PROOF_AUDIT.md, "Tombstone-run compression").

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem keep_iff (R : List EventId) (x : MergeItem) :
    (!R.contains x.id) = true ↔ x.id ∉ R := by
  constructor
  · intro h hm; rw [contains_of_mem hm] at h; cases h
  · intro h; cases hc : R.contains x.id
    · rfl
    · exact absurd (mem_of_contains hc) h

theorem findMergeItem_dropIds (R : List EventId) (items : MergeItems) (id : EventId)
    (hid : id ∉ R) : findMergeItem (dropIds R items) id = findMergeItem items id := by
  unfold findMergeItem dropIds
  induction items with
  | nil => rfl
  | cons x l ih =>
      simp only [List.filter_cons]
      by_cases hk : (!R.contains x.id) = true
      · rw [ite_eq_left hk, List.find?_cons, List.find?_cons, ih]
      · rw [ite_eq_right hk, List.find?_cons, ih]
        cases hb : (x.id == id)
        · rfl
        · exfalso; apply hk; rw [keep_iff, (eid_beq_iff _ _).mp hb]; exact hid

theorem replaceMergeItem_dropIds (R : List EventId) (items : MergeItems) (y : MergeItem)
    (hid : y.id ∉ R) :
    replaceMergeItem (dropIds R items) y = (replaceMergeItem items y).map (dropIds R) := by
  unfold replaceMergeItem dropIds
  have hany : (items.filter (fun x => !R.contains x.id)).any (fun item => item.id == y.id) =
      items.any (fun item => item.id == y.id) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, _⟩, h⟩; exact ⟨x, hx, h⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨x, ⟨hx, ?_⟩, h⟩
      rw [keep_iff, (eid_beq_iff _ _).mp h]; exact hid
  rw [hany]
  split
  · simp only [Option.map_some, Option.some.injEq]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp]
    cases hb : (x.id == y.id)
    · simp
    · simp only [ite_true]
      rw [(eid_beq_iff _ _).mp hb]
  · rfl

/-- The common shape of the single-record prepare operations. -/
theorem op_dropIds (R : List EventId) (items : MergeItems) (id : EventId) (hid : id ∉ R)
    (cond : MergeItem → Prop) [DecidablePred cond] (g : MergeItem → MergeItem)
    (hg : ∀ x, (g x).id = x.id) :
    (do let item <- findMergeItem (dropIds R items) id
        if cond item then replaceMergeItem (dropIds R items) (g item) else none) =
      (do let item <- findMergeItem items id
          if cond item then replaceMergeItem items (g item) else none).map (dropIds R) := by
  rw [findMergeItem_dropIds R items id hid]
  cases hf : findMergeItem items id with
  | none => rfl
  | some item =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hiid : item.id = id := by
        unfold findMergeItem at hf
        have hb := List.find?_some hf
        exact (eid_beq_iff _ _).mp hb
      split
      · exact replaceMergeItem_dropIds R items (g item) (by rw [hg, hiid]; exact hid)
      · rfl

theorem retreatInsertion_dropIds (R : List EventId) (items : MergeItems) (id : EventId)
    (hid : id ∉ R) :
    retreatInsertion (dropIds R items) id = (retreatInsertion items id).map (dropIds R) :=
  op_dropIds R items id hid (fun item => (item.prepareCount == 1) = true)
    (fun item => { item with prepareCount := 0 }) (fun _ => rfl)

theorem advanceInsertion_dropIds (R : List EventId) (items : MergeItems) (id : EventId)
    (hid : id ∉ R) :
    advanceInsertion (dropIds R items) id = (advanceInsertion items id).map (dropIds R) :=
  op_dropIds R items id hid (fun item => (item.prepareCount == 0) = true)
    (fun item => { item with prepareCount := 1 }) (fun _ => rfl)

theorem advanceDeletion_dropIds (R : List EventId) (items : MergeItems) (id : EventId)
    (hid : id ∉ R) :
    advanceDeletion (dropIds R items) id = (advanceDeletion items id).map (dropIds R) :=
  op_dropIds R items id hid (fun item => item.prepareCount > 0)
    (fun item => { item with prepareCount := item.prepareCount + 1 }) (fun _ => rfl)

theorem retreatDeletion_dropIds (R : List EventId) (items : MergeItems) (id : EventId)
    (hid : id ∉ R) :
    retreatDeletion (dropIds R items) id = (retreatDeletion items id).map (dropIds R) :=
  op_dropIds R items id hid (fun item => item.prepareCount ≥ 2)
    (fun item => { item with prepareCount := item.prepareCount - 1 }) (fun _ => rfl)

/-- Removed records are prepare-invisible, so prepare-index lookup is unchanged. -/
theorem insertionAtPrepareIndex_dropIds (R : List EventId) (items : MergeItems)
    (hinv : ∀ x ∈ items, x.id ∈ R → visibleInPrepare x = false) (i : Nat) :
    insertionAtPrepareIndex (dropIds R items) i = insertionAtPrepareIndex items i := by
  unfold insertionAtPrepareIndex dropIds
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro x hx
  by_cases hR : x.id ∈ R
  · rw [hinv x hx hR]; simp
  · rw [(keep_iff R x).mpr hR]; simp

/-! ## State-level commutation -/

/-- An event whose retreat/advance never touches a removed record. -/
def SafeFor (R : List EventId) (D : List RecordedDeletion) (e : Event) : Prop :=
  (∀ i v, e.op = .insert i v → e.id ∉ R) ∧
  (∀ t, (D.find? (fun d => d.deletionId == e.id)).map RecordedDeletion.targetId = some t → t ∉ R)

theorem retreatApplied_dropState (R : List EventId) (s : MergeState) (e : Event)
    (h : SafeFor R s.deletions e) :
    retreatAppliedEvent (dropState R s) e = (retreatAppliedEvent s e).map (dropState R) := by
  unfold retreatAppliedEvent
  cases hop : e.op with
  | insert i v =>
      simp only [dropState]
      rw [retreatInsertion_dropIds R s.items e.id (h.1 i v hop)]
      cases retreatInsertion s.items e.id <;> rfl
  | delete j =>
      unfold retreatRecordedDeletion recordedDeletionTarget
      simp only [dropState]
      cases ht : (s.deletions.find? (fun d => d.deletionId == e.id)).map RecordedDeletion.targetId with
      | none => rfl
      | some t =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [retreatDeletion_dropIds R s.items t (h.2 t ht)]
          cases retreatDeletion s.items t <;> rfl

theorem advanceApplied_dropState (R : List EventId) (s : MergeState) (e : Event)
    (h : SafeFor R s.deletions e) :
    advanceAppliedEvent (dropState R s) e = (advanceAppliedEvent s e).map (dropState R) := by
  unfold advanceAppliedEvent
  cases hop : e.op with
  | insert i v =>
      simp only [dropState]
      rw [advanceInsertion_dropIds R s.items e.id (h.1 i v hop)]
      cases advanceInsertion s.items e.id <;> rfl
  | delete j =>
      unfold advanceRecordedDeletion recordedDeletionTarget
      simp only [dropState]
      cases ht : (s.deletions.find? (fun d => d.deletionId == e.id)).map RecordedDeletion.targetId with
      | none => rfl
      | some t =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [advanceDeletion_dropIds R s.items t (h.2 t ht)]
          cases advanceDeletion s.items t <;> rfl

theorem retreatApplied_dels (s s' : MergeState) (e : Event) (h : retreatAppliedEvent s e = some s') :
    s'.deletions = s.deletions :=
  retreatAppliedEvent_preserves_records s s' e h

theorem advanceApplied_dels (s s' : MergeState) (e : Event) (h : advanceAppliedEvent s e = some s') :
    s'.deletions = s.deletions :=
  advanceAppliedEvent_preserves_records s s' e h

theorem fold_dropState (R : List EventId) (D : List RecordedDeletion)
    (step : MergeState → Event → Option MergeState)
    (hcomm : ∀ s e, s.deletions = D → SafeFor R D e → step (dropState R s) e = (step s e).map (dropState R))
    (hdel : ∀ s s' e, step s e = some s' → s'.deletions = s.deletions) :
    ∀ (L : EventGraph) (s : MergeState), s.deletions = D → (∀ e ∈ L, SafeFor R D e) →
      L.foldlM step (dropState R s) = (L.foldlM step s).map (dropState R) := by
  intro L
  induction L with
  | nil => intro s _ _; rfl
  | cons e L ih =>
      intro s hD hL
      simp only [List.foldlM_cons]
      rw [hcomm s e hD (hL e (List.mem_cons_self ..))]
      cases hs : step s e with
      | none => rfl
      | some s1 =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
          exact ih s1 ((hdel s s1 e hs).trans hD) (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))

/-- **The prepare transition commutes with removal** when no planned event
    touches a removed record. -/
theorem changePrepareVersion_dropState (R : List EventId) (s : MergeState) (applied : EventGraph)
    (old new : List EventId)
    (hsafe : ∀ e ∈ eventsToRetreat applied old new ++ eventsToAdvance applied old new,
      SafeFor R s.deletions e) :
    changePrepareVersion (dropState R s) applied old new =
      (changePrepareVersion s applied old new).map (dropState R) := by
  unfold changePrepareVersion
  rw [fold_dropState R s.deletions (fun current event => retreatAppliedEvent current event)
    (fun s' e hD hs => by rw [← hD] at hs; exact retreatApplied_dropState R s' e hs)
    (fun s1 s2 e h => retreatApplied_dels s1 s2 e h) _ s rfl
    (fun e he => hsafe e (List.mem_append_left _ he))]
  cases hr : (eventsToRetreat applied old new).foldlM (fun current event => retreatAppliedEvent current event) s with
  | none => rfl
  | some r =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      have hrD : r.deletions = s.deletions := by
        have := fold_preserves_dels (eventsToRetreat applied old new) s r hr
        exact this
      rw [fold_dropState R s.deletions (fun current event => advanceAppliedEvent current event)
        (fun s' e hD hs => by rw [← hD] at hs; exact advanceApplied_dropState R s' e hs)
        (fun s1 s2 e h => advanceApplied_dels s1 s2 e h) _ r hrD
        (fun e he => hsafe e (List.mem_append_right _ he))]
where
  fold_preserves_dels : ∀ (L : EventGraph) (s r : MergeState),
      L.foldlM (fun current event => retreatAppliedEvent current event) s = some r →
      r.deletions = s.deletions :=
    fun L s r h => retreatFold_same_records L s r h

/-- **New deletions commute with removal** of prepare-invisible records. -/
theorem applyNewDeletion_dropState (R : List EventId) (s : MergeState) (did : EventId) (idx : Nat)
    (hinv : ∀ x ∈ s.items, x.id ∈ R → visibleInPrepare x = false) :
    applyNewDeletion (dropState R s) did idx = (applyNewDeletion s did idx).map (dropState R) := by
  unfold applyNewDeletion recordedDeletionTarget resolveDeletion
  by_cases hdup : ((s.deletions.find? (fun d => d.deletionId == did)).map RecordedDeletion.targetId).isSome = true
  · simp only [dropState, hdup, ite_true, Option.map_none]
  · simp only [dropState, hdup, Bool.false_eq_true, ite_false]
    rw [insertionAtPrepareIndex_dropIds R s.items hinv idx]
    cases ht : insertionAtPrepareIndex s.items idx with
    | none => rfl
    | some t =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        have htR : t ∉ R := by
          intro htR
          unfold insertionAtPrepareIndex at ht
          cases hx : (s.items.filter visibleInPrepare)[idx]? with
          | none => rw [hx] at ht; cases ht
          | some x =>
              rw [hx] at ht; simp only [Option.map_some, Option.some.injEq] at ht
              have hxF := List.mem_of_getElem? hx
              have := hinv x (List.mem_filter.mp hxF).1 (ht ▸ htR)
              rw [(List.mem_filter.mp hxF).2] at this; cases this
        rw [findMergeItem_dropIds R s.items t htR]
        cases hf : findMergeItem s.items t with
        | none => rfl
        | some item =>
            simp only [Option.bind_some]
            have hiid : item.id = t := by
              unfold findMergeItem at hf
              have hb := List.find?_some hf
              exact (eid_beq_iff _ _).mp hb
            by_cases hc : (item.prepareCount == 1) = true
            · simp only [hc, ite_true]
              rw [replaceMergeItem_dropIds R s.items _ (by simp only; rw [hiid]; exact htR)]
              cases replaceMergeItem s.items _ <;> rfl
            · simp only [hc, Bool.false_eq_true, ite_false]; rfl

/-! ## Reindexing after removal -/

/-- Position of index `k` of `L` after removal: the number of kept records before it. -/
def sig (R : List EventId) (L : MergeItems) (k : Nat) : Nat := (dropIds R (L.take k)).length

theorem dropIds_append (R : List EventId) (A B : MergeItems) :
    dropIds R (A ++ B) = dropIds R A ++ dropIds R B := by unfold dropIds; rw [List.filter_append]

theorem drop_dropIds (R : List EventId) (L : MergeItems) (g : Nat) :
    (dropIds R L).drop (sig R L g) = dropIds R (L.drop g) := by
  have h : dropIds R L = dropIds R (L.take g) ++ dropIds R (L.drop g) := by
    rw [← dropIds_append, List.take_append_drop]
  rw [h]; unfold sig; exact List.drop_left

theorem getElem_dropIds (R : List EventId) (L : MergeItems) (k : Nat) (x : MergeItem)
    (hx : L[k]? = some x) (hk : x.id ∉ R) : (dropIds R L)[sig R L k]? = some x := by
  have hlt : k < L.length := by
    rcases Nat.lt_or_ge k L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  have hdrop : L.drop k = x :: L.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hlt]; rw [List.getElem?_eq_getElem hlt] at hx; cases hx; rfl
  have := drop_dropIds R L k
  rw [hdrop] at this
  have hkeep : (!R.contains x.id) = true := (keep_iff R x).mpr hk
  unfold dropIds at this
  rw [List.filter_cons, ite_eq_left hkeep] at this
  rw [← List.head?_drop]
  show (List.drop (sig R L k) (List.filter (fun x => !R.contains x.id) L)).head? = some x
  rw [this]; rfl

theorem sig_succ_keep (R : List EventId) (L : MergeItems) (k : Nat) (x : MergeItem)
    (hx : L[k]? = some x) (hk : x.id ∉ R) : sig R L (k + 1) = sig R L k + 1 := by
  have hlt : k < L.length := by
    rcases Nat.lt_or_ge k L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  unfold sig
  rw [List.take_add_one, dropIds_append, List.length_append, List.getElem?_eq_getElem hlt]
  rw [List.getElem?_eq_getElem hlt] at hx; cases hx
  have hkeep : (!R.contains L[k].id) = true := (keep_iff R _).mpr hk
  simp [dropIds, hkeep]

theorem sig_succ_drop (R : List EventId) (L : MergeItems) (k : Nat) (x : MergeItem)
    (hx : L[k]? = some x) (hk : x.id ∈ R) : sig R L (k + 1) = sig R L k := by
  have hlt : k < L.length := by
    rcases Nat.lt_or_ge k L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  unfold sig
  rw [List.take_add_one, dropIds_append, List.length_append, List.getElem?_eq_getElem hlt]
  rw [List.getElem?_eq_getElem hlt] at hx; cases hx
  have hkeep : (!R.contains L[k].id) = false := by
    cases h : (!R.contains L[k].id)
    · rfl
    · exact absurd hk ((keep_iff R _).mp h)
  simp [dropIds, hkeep]

theorem sig_mono (R : List EventId) (L : MergeItems) (a b : Nat) (h : a ≤ b) :
    sig R L a ≤ sig R L b := by
  unfold sig
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, dropIds_append, List.length_append]; omega

/-- `sig` is strictly increasing from a kept index. -/
theorem sig_strict (R : List EventId) (L : MergeItems) (a b : Nat) (x : MergeItem)
    (hx : L[a]? = some x) (hk : x.id ∉ R) (h : a < b) : sig R L a < sig R L b := by
  have := sig_succ_keep R L a x hx hk
  have := sig_mono R L (a + 1) b h
  omega

theorem sig_length (R : List EventId) (L : MergeItems) : sig R L L.length = (dropIds R L).length := by
  unfold sig; rw [List.take_length]

theorem recordIndexOfId_none (L : MergeItems) (w : EventId) (hw : w ∉ L.map MergeItem.id) :
    recordIndexOfId L w = none := by
  unfold recordIndexOfId
  apply List.find?_eq_none.mpr
  intro i hi
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  intro hb
  exact hw (List.mem_map.mpr ⟨L[i], List.getElem_mem hi, (eid_beq_iff _ _).mp hb⟩)

/-- Record lookup by ID after removal. -/
theorem recordIndexOfId_dropIds (R : List EventId) (L : MergeItems)
    (hnd : (L.map MergeItem.id).Nodup) (w : EventId) (hw : w ∉ R) :
    recordIndexOfId (dropIds R L) w = (recordIndexOfId L w).map (sig R L) := by
  by_cases hm : w ∈ L.map MergeItem.id
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hxk : L[k]? = some x := by rw [List.getElem?_eq_getElem hk, hkx]
    have hsplit : L.map MergeItem.id = (L.take k).map MergeItem.id ++ x.id :: (L.drop (k + 1)).map MergeItem.id := by
      rw [← List.map_cons, ← List.map_append]
      congr 1
      rw [← hkx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    rw [recordIndexOfId_split L hnd _ _ x.id hsplit]
    have hndD : ((dropIds R L).map MergeItem.id).Nodup := hnd.sublist ((List.filter_sublist).map _)
    have hsplitD : (dropIds R L).map MergeItem.id =
        (dropIds R (L.take k)).map MergeItem.id ++ x.id :: (dropIds R (L.drop (k + 1))).map MergeItem.id := by
      conv => lhs; rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk, hkx]
      rw [dropIds_append]
      unfold dropIds
      rw [List.filter_cons, ite_eq_left ((keep_iff R x).mpr hw)]
      simp
    rw [recordIndexOfId_split (dropIds R L) hndD _ _ x.id hsplitD]
    simp [sig, Nat.min_eq_left (Nat.le_of_lt hk)]
  · rw [recordIndexOfId_none L w hm, recordIndexOfId_none]
    · rfl
    · intro h
      obtain ⟨x, hx, hxw⟩ := List.mem_map.mp h
      exact hm (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxw⟩)

/-! ## Prepare gaps after removal of prepare-invisible records -/

theorem visIdx_dropIds (R : List EventId) :
    ∀ (L : MergeItems), (∀ x ∈ L, x.id ∈ R → visibleInPrepare x = false) →
      visIdx (dropIds R L) = (visIdx L).map (sig R L) := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons x l ih =>
      intro hinv
      have ih' := ih (fun y hy => hinv y (List.mem_cons_of_mem _ hy))
      by_cases hk : x.id ∈ R
      · have hv := hinv x (List.mem_cons_self ..) hk
        have hd : dropIds R (x :: l) = dropIds R l := by
          unfold dropIds; rw [List.filter_cons, ite_eq_right (by rw [keep_iff]; exact fun h => h hk)]
        rw [hd, ih', visIdx_cons, ite_eq_right (by rw [hv]; simp), List.nil_append, List.map_map]
        apply List.map_congr_left
        intro r _
        simp only [Function.comp, sig, List.take_succ_cons]
        unfold dropIds; rw [List.filter_cons, ite_eq_right (by rw [keep_iff]; exact fun h => h hk)]
      · have hd : dropIds R (x :: l) = x :: dropIds R l := by
          unfold dropIds; rw [List.filter_cons, ite_eq_left ((keep_iff R x).mpr hk)]
        rw [hd, visIdx_cons, visIdx_cons, ih', List.map_append, List.map_map, List.map_map]
        congr 1
        · split <;> simp [sig, dropIds]
        · apply List.map_congr_left
          intro r _
          simp only [Function.comp, sig, List.take_succ_cons]
          unfold dropIds; rw [List.filter_cons, ite_eq_left ((keep_iff R x).mpr hk)]; rfl

theorem prepareGapIndex_dropIds (R : List EventId) (L : MergeItems)
    (hinv : ∀ x ∈ L, x.id ∈ R → visibleInPrepare x = false) (idx : Nat) :
    prepareGapIndex (dropIds R L) idx = (prepareGapIndex L idx).map (sig R L) := by
  have hvis : (dropIds R L).filter visibleInPrepare = L.filter visibleInPrepare := by
    unfold dropIds; rw [List.filter_filter]
    apply List.filter_congr; intro x hx
    by_cases hR : x.id ∈ R
    · rw [hinv x hx hR]; simp
    · rw [(keep_iff R x).mpr hR]; simp
  unfold prepareGapIndex
  simp only [hvis]
  by_cases h1 : idx > (L.filter visibleInPrepare).length
  · simp [h1]
  · simp only [h1, ite_false]
    by_cases h0 : idx = 0
    · subst h0; simp [sig, dropIds]
    · have h0' : (idx == 0) = false := by simp [h0]
      simp only [h0', Bool.false_eq_true, ite_false]
      have hr : recordIndexAtPrepareIndex (dropIds R L) (idx - 1) =
          (recordIndexAtPrepareIndex L (idx - 1)).map (sig R L) := by
        show (visIdx (dropIds R L))[idx - 1]? = ((visIdx L)[idx - 1]?).map (sig R L)
        rw [visIdx_dropIds R L hinv, List.getElem?_map]
      rw [hr]
      cases hrr : recordIndexAtPrepareIndex L (idx - 1) with
      | none => rfl
      | some r =>
          simp only [Option.map_some, Option.some.injEq]
          have hmem : r ∈ visIdx L := List.mem_of_getElem? hrr
          unfold visIdx at hmem
          obtain ⟨hrl, hp⟩ := List.mem_filter.mp hmem
          rw [List.mem_range] at hrl
          rw [List.getElem?_eq_getElem hrl] at hp
          have hkeep : L[r].id ∉ R := by
            intro h
            have := hinv L[r] (List.getElem_mem hrl) h
            simp only at hp; rw [this] at hp; cases hp
          exact (sig_succ_keep R L r L[r] (List.getElem?_eq_getElem hrl) hkeep).symm

/-! ## Anchors after removal -/

/-- An origin that is not removed. -/
def OkOrigin (R : List EventId) (w : Option EventId) : Prop := ∀ v, w = some v → v ∉ R

/-- Indices that keep their meaning: kept records, or the end. -/
def KeptIdx (R : List EventId) (L : MergeItems) (m : Nat) : Prop :=
  m = L.length ∨ ∃ y, L[m]? = some y ∧ y.id ∉ R

theorem sig_lt_iff (R : List EventId) (L : MergeItems) (a b : Nat)
    (ha : KeptIdx R L a) (hb : KeptIdx R L b) (hal : a ≤ L.length) (hbl : b ≤ L.length) :
    (sig R L a < sig R L b ↔ a < b) ∧ (sig R L a = sig R L b ↔ a = b) := by
  have strict : ∀ x y, KeptIdx R L x → y ≤ L.length → x < y → sig R L x < sig R L y := by
    intro x y hx hy hxy
    rcases hx with hx | ⟨z, hz, hzR⟩
    · omega
    · exact sig_strict R L x y z hz hzR hxy
  constructor
  · constructor
    · intro h
      rcases Nat.lt_or_ge a b with h' | h'
      · exact h'
      · rcases Nat.eq_or_lt_of_le h' with h'' | h''
        · rw [h''] at h; omega
        · have := strict b a hb hal h''; omega
    · intro h; exact strict a b ha hbl h
  · constructor
    · intro h
      rcases Nat.lt_trichotomy a b with h' | h' | h'
      · have := strict a b ha hbl h'; omega
      · exact h'
      · have := strict b a hb hal h'; omega
    · intro h; rw [h]

theorem recordIndex_kept (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (v : EventId) (hv : v ∉ R) :
    KeptIdx R L ((recordIndexOfId L v).getD L.length) ∧ (recordIndexOfId L v).getD L.length ≤ L.length := by
  by_cases hm : v ∈ L.map MergeItem.id
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hsplit : L.map MergeItem.id = (L.take k).map MergeItem.id ++ x.id :: (L.drop (k + 1)).map MergeItem.id := by
      rw [← List.map_cons, ← List.map_append]
      congr 1
      rw [← hkx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    rw [recordIndexOfId_split L hnd _ _ x.id hsplit]
    simp only [List.length_map, List.length_take, Option.getD_some]
    refine ⟨Or.inr ⟨x, ?_, hv⟩, by omega⟩
    rw [Nat.min_eq_left (Nat.le_of_lt hk), List.getElem?_eq_getElem hk, hkx]
  · rw [recordIndexOfId_none L v hm]; exact ⟨Or.inl rfl, Nat.le_refl _⟩

theorem rightAnchor_dropIds (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (w : Option EventId) (hw : OkOrigin R w) :
    rightAnchorPosition (dropIds R L) w = sig R L (rightAnchorPosition L w) := by
  cases w with
  | none => simp only [rightAnchorPosition]; rw [sig_length]
  | some v =>
      simp only [rightAnchorPosition]
      rw [recordIndexOfId_dropIds R L hnd v (hw v rfl)]
      cases recordIndexOfId L v with
      | none => simp only [Option.map_none, Option.getD_none]; rw [sig_length]
      | some k => rfl

theorem leftAnchor_dropIds (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (w : Option EventId) (hw : OkOrigin R w) :
    leftAnchorPosition (dropIds R L) w =
      (match w with
       | none => 0
       | some _ => sig R L (leftAnchorPosition L w - 1) + 1) := by
  cases w with
  | none => rfl
  | some v =>
      simp only [leftAnchorPosition, Nat.add_sub_cancel]
      rw [recordIndexOfId_dropIds R L hnd v (hw v rfl)]
      cases recordIndexOfId L v with
      | none => simp only [Option.map_none, Option.getD_none]; rw [sig_length]
      | some k => rfl

theorem rightAnchor_kept (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (w : Option EventId) (hw : OkOrigin R w) :
    KeptIdx R L (rightAnchorPosition L w) ∧ rightAnchorPosition L w ≤ L.length := by
  cases w with
  | none => exact ⟨Or.inl rfl, Nat.le_refl _⟩
  | some v => exact recordIndex_kept R L hnd v (hw v rfl)

theorem leftAnchor_cmp (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (w₁ w₂ : Option EventId) (h₁ : OkOrigin R w₁) (h₂ : OkOrigin R w₂) :
    (leftAnchorPosition (dropIds R L) w₁ < leftAnchorPosition (dropIds R L) w₂ ↔
        leftAnchorPosition L w₁ < leftAnchorPosition L w₂) ∧
      (leftAnchorPosition (dropIds R L) w₁ = leftAnchorPosition (dropIds R L) w₂ ↔
        leftAnchorPosition L w₁ = leftAnchorPosition L w₂) := by
  rw [leftAnchor_dropIds R L hnd w₁ h₁, leftAnchor_dropIds R L hnd w₂ h₂]
  cases w₁ with
  | none =>
      cases w₂ with
      | none => simp [leftAnchorPosition]
      | some v => simp [leftAnchorPosition]
  | some v₁ =>
      cases w₂ with
      | none => simp [leftAnchorPosition]
      | some v₂ =>
          simp only [leftAnchorPosition, Nat.add_sub_cancel]
          obtain ⟨k1, l1⟩ := recordIndex_kept R L hnd v₁ (h₁ v₁ rfl)
          obtain ⟨k2, l2⟩ := recordIndex_kept R L hnd v₂ (h₂ v₂ rfl)
          obtain ⟨hlt, heq⟩ := sig_lt_iff R L _ _ k1 k2 l1 l2
          constructor
          · rw [Nat.add_lt_add_iff_right, hlt]; omega
          · rw [Nat.add_right_cancel_iff, heq]; omega

theorem rightAnchor_cmp (R : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (w₁ w₂ : Option EventId) (h₁ : OkOrigin R w₁) (h₂ : OkOrigin R w₂) :
    (rightAnchorPosition (dropIds R L) w₁ < rightAnchorPosition (dropIds R L) w₂ ↔
        rightAnchorPosition L w₁ < rightAnchorPosition L w₂) ∧
      (rightAnchorPosition (dropIds R L) w₁ = rightAnchorPosition (dropIds R L) w₂ ↔
        rightAnchorPosition L w₁ = rightAnchorPosition L w₂) := by
  rw [rightAnchor_dropIds R L hnd w₁ h₁, rightAnchor_dropIds R L hnd w₂ h₂]
  obtain ⟨k1, l1⟩ := rightAnchor_kept R L hnd w₁ h₁
  obtain ⟨k2, l2⟩ := rightAnchor_kept R L hnd w₂ h₂
  exact sig_lt_iff R L _ _ k1 k2 l1 l2

/-! ## The scan after removal -/

theorem sig_ite (R : List EventId) (L : MergeItems) (c : Prop) [Decidable c] (a b : Nat) :
    (if c then sig R L a else sig R L b) = sig R L (if c then a else b) := by
  split <;> rfl

/-- **The scan loop commutes with removal**, as long as no removed record is
    reached before a present record and the anchor comparisons agree. -/
theorem loop_dropIds (R : List EventId) (L : MergeItems) (n : MergeItem)
    (left right left' right' : Nat)
    (hcmp : ∀ y ∈ L, y.prepareCount = 0 → y.id ∉ R →
      (leftAnchorPosition (dropIds R L) y.originLeft < left' ↔ leftAnchorPosition L y.originLeft < left) ∧
      (leftAnchorPosition (dropIds R L) y.originLeft = left' ↔ leftAnchorPosition L y.originLeft = left) ∧
      (rightAnchorPosition (dropIds R L) y.rightParent = right' ↔ rightAnchorPosition L y.rightParent = right) ∧
      (rightAnchorPosition (dropIds R L) y.rightParent < right' ↔ rightAnchorPosition L y.rightParent < right)) :
    ∀ f i d s, f = L.length - i →
      (∀ j y, i ≤ j → L[j]? = some y → y.id ∈ R →
        ∃ j0 y0, i ≤ j0 ∧ j0 < j ∧ L[j0]? = some y0 ∧ y0.prepareCount ≠ 0) →
      scanInsertionGap.loop (dropIds R L) n left' right' ((dropIds R L).length - sig R L i)
          (sig R L i) (sig R L d) s =
        sig R L (scanInsertionGap.loop L n left right f i d s) := by
  intro f
  induction f with
  | zero =>
      intro i d s hf _
      have hi : L.length ≤ i := by omega
      have hs : sig R L i = (dropIds R L).length := by
        rw [← sig_length]; unfold sig; rw [List.take_of_length_le hi, List.take_length]
      rw [hs, Nat.sub_self]; rfl
  | succ f ih =>
      intro i d s hf hP
      have hi : i < L.length := by omega
      have hget : L[i]? = some L[i] := List.getElem?_eq_getElem hi
      have hyR : L[i].id ∉ R := by
        intro hR
        obtain ⟨j0, _, h1, h2, _, _⟩ := hP i L[i] (Nat.le_refl _) hget hR
        omega
      have hget' := getElem_dropIds R L i L[i] hget hyR
      have hsucc := sig_succ_keep R L i L[i] hget hyR
      have hle : sig R L (i + 1) ≤ (dropIds R L).length := by
        rw [← sig_length]; exact sig_mono R L _ _ (by omega)
      have hfuel : (dropIds R L).length - sig R L i = ((dropIds R L).length - sig R L (i + 1)) + 1 := by
        omega
      rw [hfuel]
      by_cases hc : L[i].prepareCount = 0
      · obtain ⟨c1, c2, c3, c4⟩ := hcmp L[i] (List.getElem_mem hi) hc hyR
        have hP' : ∀ j y, i + 1 ≤ j → L[j]? = some y → y.id ∈ R →
            ∃ j0 y0, i + 1 ≤ j0 ∧ j0 < j ∧ L[j0]? = some y0 ∧ y0.prepareCount ≠ 0 := by
          intro j y hj hy hR
          obtain ⟨j0, y0, h1, h2, h3, h4⟩ := hP j y (by omega) hy hR
          refine ⟨j0, y0, ?_, h2, h3, h4⟩
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; rw [hget] at h3; cases h3; exact absurd hc h4
          · omega
        have hne : (L[i].prepareCount != 0) = false := by simp [hc]
        have e2 : (leftAnchorPosition (dropIds R L) L[i].originLeft == left') =
            (leftAnchorPosition L L[i].originLeft == left) := by
          apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact c2
        have e3 : (rightAnchorPosition (dropIds R L) L[i].rightParent == right') =
            (rightAnchorPosition L L[i].rightParent == right) := by
          apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact c3
        simp only [scanInsertionGap.loop, hget, hget', hne, Bool.false_eq_true, ite_false,
          propext c1, e2, e3, propext c4]
        by_cases h1 : leftAnchorPosition L L[i].originLeft < left
        · simp only [h1, ite_true]
        · simp only [h1, ite_false]
          split
          · rfl
          · rw [← hsucc, sig_ite]
            exact ih (i + 1) _ _ (by omega) hP'
      · have hne : (L[i].prepareCount != 0) = true := by simp [hc]
        simp only [scanInsertionGap.loop, hget, hget', hne, ite_true]

/-- The first present record after the gap is unaffected by the removal. -/
theorem find_dropIds (R : List EventId) (p : MergeItem → Bool) :
    ∀ (l : MergeItems), (∀ x ∈ l, x.id ∈ R → p x = true) →
      (∀ y, l.find? p = some y → y.id ∉ R) → (dropIds R l).find? p = l.find? p := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons x l ih =>
      intro hR hf
      by_cases hp : p x = true
      · have hx : x.id ∉ R := hf x (by simp [hp])
        unfold dropIds; rw [List.filter_cons, ite_eq_left ((keep_iff R x).mpr hx)]
        simp [hp]
      · have hx : x.id ∉ R := fun h => hp (hR x (List.mem_cons_self ..) h)
        unfold dropIds; rw [List.filter_cons, ite_eq_left ((keep_iff R x).mpr hx)]
        rw [List.find?_cons, List.find?_cons]
        simp only [hp]
        exact ih (fun y hy => hR y (List.mem_cons_of_mem _ hy))
          (fun y hy => hf y (by rw [List.find?_cons]; simp [hp, hy]))

/-! ## New insertions commute with removal -/

/-- Hypotheses on a prepared record list for the insertion simulation. -/
structure InsSafe (R : List EventId) (L : MergeItems) : Prop where
  nd : (L.map MergeItem.id).Nodup
  pres : ∀ x ∈ L, x.id ∈ R → x.prepareCount ≥ 2
  pred : ∀ j y, L[j]? = some y → y.id ∈ R → ∃ p, j ≥ 1 ∧ L[j - 1]? = some p ∧ p.prepareCount ≥ 2
  anch : ∀ y ∈ L, y.prepareCount = 0 → OkOrigin R y.originLeft ∧ OkOrigin R y.rightParent

theorem InsSafe.invis {R : List EventId} {L : MergeItems} (h : InsSafe R L) :
    ∀ x ∈ L, x.id ∈ R → visibleInPrepare x = false := by
  intro x hx hR
  have := h.pres x hx hR
  unfold visibleInPrepare
  cases hb : (x.prepareCount == 1)
  · rfl
  · rw [beq_iff_eq] at hb; omega

/-- Removed records never come before the first present record after a gap. -/
theorem InsSafe.before_present {R : List EventId} {L : MergeItems} (h : InsSafe R L)
    (g : Nat) (hg : g = 0 ∨ ∃ y, L[g - 1]? = some y ∧ y.prepareCount = 1) :
    ∀ j y, g ≤ j → L[j]? = some y → y.id ∈ R →
      ∃ j0 y0, g ≤ j0 ∧ j0 < j ∧ L[j0]? = some y0 ∧ y0.prepareCount ≠ 0 := by
  intro j y hj hy hR
  obtain ⟨p, hj1, hp, hpc⟩ := h.pred j y hy hR
  rcases Nat.lt_or_ge (j - 1) g with hlt | hge
  · exfalso
    have hjg : j = g := by omega
    rcases hg with h0 | ⟨y', hy', hy'c⟩
    · omega
    · rw [← hjg] at hy'; rw [hp] at hy'; cases hy'; omega
  · exact ⟨j - 1, p, hge, by omega, hp, by omega⟩

theorem applyNewInsertion_dropState (R : List EventId) (s : MergeState) (id : EventId) (idx : Nat)
    (v : Char) (hid : id ∉ R) (h : InsSafe R s.items) :
    applyNewInsertion (dropState R s) id idx v = (applyNewInsertion s id idx v).map (dropState R) := by
  unfold applyNewInsertion
  have hf0 := findMergeItem_dropIds R s.items id hid
  by_cases hdup : (findMergeItem s.items id).isSome = true
  · simp [dropState, hf0, hdup]
  · simp only [dropState, hf0, hdup, Bool.false_eq_true, ite_false]
    rw [prepareGapIndex_dropIds R s.items h.invis idx]
    cases hgap : prepareGapIndex s.items idx with
    | none => rfl
    | some g =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        -- the gap's left neighbour
        have hgcase : g = 0 ∨ ∃ y, s.items[g - 1]? = some y ∧ y.prepareCount = 1 := by
          by_cases hg0 : g = 0
          · exact Or.inl hg0
          · obtain ⟨y, hy, hvis⟩ := gap_left_visible s.items idx g hgap hg0
            refine Or.inr ⟨y, hy, ?_⟩
            unfold visibleInPrepare at hvis; exact (beq_iff_eq.mp hvis)
        have hleft : (if (sig R s.items g == 0) = true then none
              else ((dropIds R s.items)[sig R s.items g - 1]?).map MergeItem.id) =
            (if (g == 0) = true then none else (s.items[g - 1]?).map MergeItem.id) := by
          by_cases hg0 : g = 0
          · subst hg0; simp [sig, dropIds]
          · obtain ⟨y, hy, hvis⟩ := gap_left_visible s.items idx g hgap hg0
            have hyc : y.prepareCount = 1 := by unfold visibleInPrepare at hvis; exact beq_iff_eq.mp hvis
            have hyR : y.id ∉ R := fun hR => by have := h.pres y (List.mem_of_getElem? hy) hR; omega
            have hs := sig_succ_keep R s.items (g - 1) y hy hyR
            rw [show g - 1 + 1 = g by omega] at hs
            have hne : sig R s.items g ≠ 0 := by omega
            have hb1 : (sig R s.items g == 0) = false := by simp [hne]
            have hb2 : (g == 0) = false := by simp [hg0]
            simp only [hb1, hb2, Bool.false_eq_true, ite_false]
            rw [hs, Nat.add_sub_cancel, getElem_dropIds R s.items (g - 1) y hy hyR, hy]
        rw [hleft]
        generalize hl : (if (g == 0) = true then none else (s.items[g - 1]?).map MergeItem.id) = left
        -- the first present record after the gap is kept
        have hfirst : ∀ y, (s.items.drop g).find? (fun item => decide (item.prepareCount > 0)) = some y →
            y.id ∉ R := by
          intro y hy hR
          obtain ⟨_, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hy
          have hyj : s.items[g + as.length]? = some y := by
            rw [← List.getElem?_drop, hsplit]; simp
          obtain ⟨j0, y0, h1, h2, h3, h4⟩ :=
            h.before_present g hgcase (g + as.length) y (by omega) hyj hR
          have hy0 : y0 ∈ as := by
            have : (s.items.drop g)[j0 - g]? = some y0 := by
              rw [List.getElem?_drop, show g + (j0 - g) = j0 by omega]; exact h3
            rw [hsplit, List.getElem?_append_left (by omega)] at this
            exact List.mem_of_getElem? this
          have := has y0 hy0; simp at this; omega
        have hright : insertionRightParent (dropIds R s.items) (sig R s.items g) left =
            insertionRightParent s.items g left := by
          unfold insertionRightParent firstPresentAfter
          rw [drop_dropIds, find_dropIds R _ _ (fun x hx hR => by
            have := h.pres x (List.mem_of_mem_drop hx) hR; simp; omega) hfirst]
        rw [hright]
        generalize hn : (⟨id, v, 1, true, left, insertionRightParent s.items g left⟩ : MergeItem) = n
        -- origins of the new record are kept
        have hnl : OkOrigin R n.originLeft := by
          intro w hw
          rw [← hn] at hw; simp only at hw; rw [← hl] at hw
          split at hw
          · cases hw
          · cases hy : s.items[g - 1]? with
            | none => rw [hy] at hw; cases hw
            | some y =>
                rw [hy] at hw; simp only [Option.map_some, Option.some.injEq] at hw
                rename_i hgz
                have hg0 : g ≠ 0 := by intro h0; apply hgz; simp [h0]
                obtain ⟨y', hy', hvis⟩ := gap_left_visible s.items idx g hgap hg0
                rw [hy] at hy'; cases hy'
                have hyc : y.prepareCount = 1 := by unfold visibleInPrepare at hvis; exact beq_iff_eq.mp hvis
                intro hR; have := h.pres y (List.mem_of_getElem? hy) (hw ▸ hR); omega
        have hnr : OkOrigin R n.rightParent := by
          intro w hw
          rw [← hn] at hw; simp only at hw
          unfold insertionRightParent firstPresentAfter at hw
          cases hf : (s.items.drop g).find? (fun item => decide (item.prepareCount > 0)) with
          | none => rw [hf] at hw; cases hw
          | some y =>
              rw [hf] at hw; simp only at hw
              split at hw
              · cases hw; exact hfirst y hf
              · cases hw
        -- the scan
        have hscan : scanInsertionGap (dropIds R s.items) n (sig R s.items g) =
            sig R s.items (scanInsertionGap s.items n g) := by
          unfold scanInsertionGap
          apply loop_dropIds R s.items n _ _ _ _ _ _ g g false rfl (h.before_present g hgcase)
          intro y hy hc hyR
          obtain ⟨hyl, hyr⟩ := h.anch y hy hc
          obtain ⟨a1, a2⟩ := leftAnchor_cmp R s.items h.nd y.originLeft n.originLeft hyl hnl
          obtain ⟨b1, b2⟩ := rightAnchor_cmp R s.items h.nd y.rightParent n.rightParent hyr hnr
          exact ⟨a1, a2, b2, b1⟩
        rw [hscan]
        have hgle := (prepareGapIndex_spec _ _ _ hgap).1
        have hd := scanInsertionGap_le s.items n g hgle
        have hnk : (!R.contains n.id) = true := by
          rw [keep_iff]; rw [← hn]; exact hid
        have this' : dropIds R (s.items.insertIdx (scanInsertionGap s.items n g) n) =
            (dropIds R s.items).insertIdx (sig R s.items (scanInsertionGap s.items n g)) n :=
          filter_insertIdx (fun x : MergeItem => !R.contains x.id) s.items (scanInsertionGap s.items n g) n hnk hd
        simp only [dropState, this']

/-! ## Facts about the insertion position and the new record -/

/-- The scan's destination is the gap itself, or directly after a record with
    prepare count 0. -/
theorem scan_dest_loop (L : MergeItems) (n : MergeItem) (left right g : Nat) :
    ∀ f i d s, (d = g ∨ (d ≥ 1 ∧ ∃ o, L[d - 1]? = some o ∧ o.prepareCount = 0)) →
      (scanInsertionGap.loop L n left right f i d s = g ∨
        (scanInsertionGap.loop L n left right f i d s ≥ 1 ∧
          ∃ o, L[scanInsertionGap.loop L n left right f i d s - 1]? = some o ∧ o.prepareCount = 0)) := by
  intro f
  induction f with
  | zero => intro i d s hd; simpa [scanInsertionGap.loop] using hd
  | succ f ih =>
      intro i d s hd
      simp only [scanInsertionGap.loop]
      cases hget : L[i]? with
      | none => simpa using hd
      | some o =>
          simp only
          by_cases hoc : o.prepareCount = 0
          · have hne : (o.prepareCount != 0) = false := by simp [hoc]
            have hstep : ∀ (c : Prop) [Decidable c], ((if c then d else i + 1) = g ∨
                ((if c then d else i + 1) ≥ 1 ∧
                  ∃ o', L[(if c then d else i + 1) - 1]? = some o' ∧ o'.prepareCount = 0)) := by
              intro c _
              by_cases hc : c
              · rw [ite_eq_left hc]; exact hd
              · rw [ite_eq_right hc]
                exact Or.inr ⟨by omega, o, by simpa using hget, hoc⟩
            rw [ite_eq_right (by simp [hne])]
            split
            · exact hd
            · split
              · exact hd
              · exact ih (i + 1) _ _ (hstep _)
          · have : (o.prepareCount != 0) = true := by simp [hoc]
            rw [ite_eq_left this]; exact hd

theorem scan_dest (L : MergeItems) (n : MergeItem) (g : Nat) :
    scanInsertionGap L n g = g ∨
      (scanInsertionGap L n g ≥ 1 ∧ ∃ o, L[scanInsertionGap L n g - 1]? = some o ∧ o.prepareCount = 0) := by
  unfold scanInsertionGap
  exact scan_dest_loop L n _ _ g _ g g false (Or.inl rfl)

end EgWalker
