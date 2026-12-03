import EgWalker.Proofs.Fugue.OriginsCausal
import EgWalker.Proofs.Reorder.SwapCommute

/-!
# B2: insertion metadata ignores invisible records

If a prepare-invisible record `z` (count 0) is inserted anywhere into the
record list, a new insertion succeeds on the enlarged list iff it succeeds on
the original. In both cases the new record gets the **same** identity, value,
effect flag, `originLeft` and `rightParent`. Only its position may differ.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Prepare-visible positions of a concatenation -/

theorem visIdx_append (A C : MergeItems) :
    visIdx (A ++ C) = visIdx A ++ (visIdx C).map (· + A.length) := by
  induction A with
  | nil => simp [visIdx]
  | cons x A ih =>
      rw [List.cons_append, visIdx_cons, visIdx_cons, ih, List.map_append, List.map_map,
        List.append_assoc]
      congr 2

theorem prepareGapIndex_of_split (A B : MergeItems) (v : MergeItem)
    (hv : visibleInPrepare v = true) :
    prepareGapIndex (A ++ v :: B) ((A.filter visibleInPrepare).length + 1) =
      some (A.length + 1) := by
  unfold prepareGapIndex
  have hcount : ((A ++ v :: B).filter visibleInPrepare).length ≥
      (A.filter visibleInPrepare).length + 1 := by
    rw [List.filter_append, List.filter_cons, ite_eq_left hv]; simp
  rw [ite_eq_right (by omega), ite_eq_right (by simp)]
  show ((visIdx (A ++ v :: B))[(A.filter visibleInPrepare).length + 1 - 1]?).map (· + 1) = _
  rw [visIdx_append, visIdx_cons, ite_eq_left hv, Nat.add_sub_cancel, ← visIdx_length,
    List.getElem?_append_right (by omega)]
  simp

/-- A nonzero prepare gap splits the list just after the `(idx-1)`-th visible record. -/
theorem gap_split (items : MergeItems) (idx gap : Nat) (h : prepareGapIndex items idx = some gap)
    (hidx : idx ≠ 0) :
    ∃ A v B, items = A ++ v :: B ∧ visibleInPrepare v = true ∧
      idx = (A.filter visibleInPrepare).length + 1 ∧ gap = A.length + 1 := by
  have hg : gap ≠ 0 := by
    intro h0; subst h0
    have := (prepareGapIndex_spec items idx 0 h).2
    simp at this; exact hidx this.symm
  obtain ⟨v, hv, hvis⟩ := gap_left_visible items idx gap h hg
  have hlen := (prepareGapIndex_spec items idx gap h)
  have hlt : gap - 1 < items.length := by
    rcases Nat.lt_or_ge (gap - 1) items.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hv; cases hv
  refine ⟨items.take (gap - 1), v, items.drop gap, ?_, hvis, ?_, ?_⟩
  · have h1 := List.take_append_drop (gap - 1) items
    rw [List.drop_eq_getElem_cons hlt] at h1
    rw [List.getElem?_eq_getElem hlt] at hv; cases hv
    rw [show gap - 1 + 1 = gap by omega] at h1
    exact h1.symm
  · have ht : items.take gap = items.take (gap - 1) ++ [v] := by
      rw [show gap = (gap - 1) + 1 by omega, List.take_add_one, hv, Nat.add_sub_cancel]; rfl
    rw [← hlen.2, ht, List.filter_append]; simp [hvis]
  · simp; omega

theorem gap_zero_of_idx_zero (items : MergeItems) (gap : Nat)
    (h : prepareGapIndex items 0 = some gap) : gap = 0 := by
  unfold prepareGapIndex at h; simp at h; exact h.symm

/-! ## The metadata of a new insertion -/

/-- Origins of the record an insertion at prepare index `idx` would create,
    as computed by `applyNewInsertion`. -/
def insertOrigins (items : MergeItems) (gap : Nat) : Option EventId × Option EventId :=
  let left := if gap == 0 then none else (items[gap - 1]?).map MergeItem.id
  (left, insertionRightParent items gap left)

theorem insertOrigins_invisible (items : MergeItems) (p : Nat) (z : MergeItem)
    (hz : z.prepareCount = 0) (hp : p ≤ items.length) (idx gap gap' : Nat)
    (hgap : prepareGapIndex items idx = some gap)
    (hgap' : prepareGapIndex (items.insertIdx p z) idx = some gap') :
    insertOrigins (items.insertIdx p z) gap' = insertOrigins items gap := by
  have hzP : decide (z.prepareCount > 0) = false := by simp [hz]
  have hzV : visibleInPrepare z = false := by simp [visibleInPrepare, hz]
  by_cases hidx : idx = 0
  · subst hidx
    rw [gap_zero_of_idx_zero _ _ hgap, gap_zero_of_idx_zero _ _ hgap']
    unfold insertOrigins insertionRightParent firstPresentAfter
    simp only [beq_self_eq_true, ite_true, List.drop_zero]
    rw [find_insertIdx_false _ z hzP]
  · obtain ⟨A, v, B, hitems, hv, hidxA, hgapA⟩ := gap_split items idx gap hgap hidx
    -- the enlarged list splits at the same visible record
    obtain ⟨A', B', hsplit', hAf, hBf⟩ : ∃ A' B', items.insertIdx p z = A' ++ v :: B' ∧
        A'.filter visibleInPrepare = A.filter visibleInPrepare ∧
        ∀ f : MergeItem → Bool, f z = false → B'.find? f = B.find? f := by
      rw [hitems]
      by_cases hpa : p ≤ A.length
      · refine ⟨A.insertIdx p z, B, insertIdx_append_le _ _ _ _ hpa, ?_, fun _ _ => rfl⟩
        exact filter_insertIdx_false _ z hzV A p
      · refine ⟨A, B.insertIdx (p - A.length - 1) z, ?_, rfl, ?_⟩
        · rw [insertIdx_append_gt _ _ _ _ (by omega)]
          rw [show p - A.length = (p - A.length - 1) + 1 by omega, List.insertIdx_succ_cons]
          simp
        · intro f hf; exact find_insertIdx_false f z hf B _
    have hgap'v : gap' = A'.length + 1 := by
      have := prepareGapIndex_of_split A' B' v hv
      rw [← hsplit', hAf, ← hidxA, hgap'] at this
      exact Option.some.inj this
    subst hgapA; subst hgap'v
    unfold insertOrigins insertionRightParent firstPresentAfter
    rw [hsplit', hitems]
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some]
    rw [show A'.length + 1 = (A' ++ [v]).length by simp,
      show A.length + 1 = (A ++ [v]).length by simp]
    rw [show A' ++ v :: B' = (A' ++ [v]) ++ B' by simp,
      show A ++ v :: B = (A ++ [v]) ++ B by simp, List.drop_left, List.drop_left,
      hBf _ hzP]

/-- **Insertion metadata ignores invisible records.** -/
theorem applyNewInsertion_invisible (s : MergeState) (p : Nat) (z : MergeItem)
    (hz : z.prepareCount = 0) (hp : p ≤ s.items.length) (id : EventId) (idx : Nat) (v : Char)
    (hzid : z.id ≠ id) :
    (∃ m, applyNewInsertion s id idx v = some m) ↔
      (∃ m', applyNewInsertion { s with items := s.items.insertIdx p z } id idx v = some m') := by
  have hvis : ((s.items.insertIdx p z).filter visibleInPrepare).length =
      (s.items.filter visibleInPrepare).length := by
    rw [filter_insertIdx_false _ z (by simp [visibleInPrepare, hz])]
  have hfind : (findMergeItem (s.items.insertIdx p z) id).isSome =
      (findMergeItem s.items id).isSome := by
    unfold findMergeItem; rw [find_insertIdx_nomatch _ _ _ _ hzid hp]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨gap, _, hgap, _⟩ := applyNewInsertion_full_shape s m id idx v hm
    have hle := (prepareGapIndex_spec _ _ _ hgap).2
    have hidx : idx ≤ ((s.items.insertIdx p z).filter visibleInPrepare).length := by
      rw [hvis, ← hle]; exact (List.Sublist.filter _ (List.take_sublist _ _)).length_le
    obtain ⟨gap', hgap'⟩ := prepareGapIndex_some _ idx hidx
    have hnot : (findMergeItem s.items id).isSome = false := by
      cases h : (findMergeItem s.items id).isSome
      · rfl
      · simp [applyNewInsertion, h] at hm
    cases h : applyNewInsertion { s with items := s.items.insertIdx p z } id idx v with
    | some m' => exact ⟨m', rfl⟩
    | none =>
        exfalso
        simp only [applyNewInsertion] at h
        rw [hfind, hnot, hgap'] at h
        simp at h
  · rintro ⟨m', hm'⟩
    obtain ⟨gap', _, hgap', _⟩ := applyNewInsertion_full_shape _ m' id idx v hm'
    have hle := (prepareGapIndex_spec _ _ _ hgap').2
    have hidx : idx ≤ (s.items.filter visibleInPrepare).length := by
      rw [← hvis, ← hle]; exact (List.Sublist.filter _ (List.take_sublist _ _)).length_le
    obtain ⟨gap, hgap⟩ := prepareGapIndex_some _ idx hidx
    have hnot : (findMergeItem (s.items.insertIdx p z) id).isSome = false := by
      cases h : (findMergeItem (s.items.insertIdx p z) id).isSome
      · rfl
      · simp [applyNewInsertion, h] at hm'
    rw [hfind] at hnot
    cases h : applyNewInsertion s id idx v with
    | some m => exact ⟨m, rfl⟩
    | none =>
        exfalso
        simp only [applyNewInsertion] at h
        rw [hnot, hgap] at h
        simp at h

/-- The record a successful insertion creates at gap `gap`. -/
def newRecord (items : MergeItems) (id : EventId) (v : Char) (gap : Nat) : MergeItem :=
  { id := id, value := v, prepareCount := 1, effectVisible := true,
    originLeft := (insertOrigins items gap).1, rightParent := (insertOrigins items gap).2 }

/-- The record created by a successful insertion. -/
theorem applyNewInsertion_record (s m : MergeState) (id : EventId) (idx : Nat) (v : Char)
    (h : applyNewInsertion s id idx v = some m) :
    ∃ gap, prepareGapIndex s.items idx = some gap ∧
      m.items = s.items.insertIdx (scanInsertionGap s.items (newRecord s.items id v gap) gap)
        (newRecord s.items id v gap) ∧
      m.deletions = s.deletions := by
  cases hdup : (findMergeItem s.items id).isSome with
  | true => simp [applyNewInsertion, hdup] at h
  | false =>
      cases hgap : prepareGapIndex s.items idx with
      | none => simp [applyNewInsertion, hdup, hgap] at h
      | some gap =>
          refine ⟨gap, rfl, ?_⟩
          let nI := newRecord s.items id v gap
          have hresult : some { s with items := s.items.insertIdx (scanInsertionGap s.items nI gap) nI } = some m := by
            simpa [applyNewInsertion, hdup, hgap, insertOrigins, nI, newRecord] using h
          cases hresult
          exact ⟨rfl, rfl⟩

/-! ## Record IDs persist through a replay step -/

theorem ids_sublist_step (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (pre' post' : EventGraph) (e : Event) (c c' : ReplayContext) (hs : s = pre' ++ e :: post')
    (hr : pre'.foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hstep : replayOneEvent G c e = some c') :
    (c.merge.items.map MergeItem.id).Sublist (c'.merge.items.map MergeItem.id) := by
  have hm := walk_step_forward G s pre' post' e c c' hvalid ht hs hr hstep
  have hS : (stepState G c e).items.map MergeItem.id = c.merge.items.map MergeItem.id := by
    unfold stepState normalizeItems; rw [List.map_map]; rfl
  rw [← hS]
  cases hop : e.op with
  | delete j =>
      have hm' : applyNewDeletion (stepState G c e) e.id j = some c'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨it, _, _, hitems, _⟩ := applyNewDeletion_shape _ _ e.id j hm'
      have : c'.merge.items.map MergeItem.id = (stepState G c e).items.map MergeItem.id := by
        rw [hitems, List.map_map]
        apply List.map_congr_left
        intro x _
        simp only [Function.comp]
        cases hb : (x.id == it.id)
        · simp
        · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb).symm
      rw [this]; exact List.Sublist.refl _
  | insert i v =>
      have hm' : applyNewInsertion (stepState G c e) e.id i v = some c'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
      have hgle := (prepareGapIndex_spec _ _ _ hgap).1
      have hd := scanInsertionGap_le _ (newRecord (stepState G c e).items e.id v gap) gap hgle
      rw [hitems, map_insertIdx' _ _ _ _ hd]
      exact sublist_insertIdx _ _ _ (by simpa using hd)

end EgWalker
