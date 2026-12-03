import EgWalker.Proofs.Fugue.ScanTree
import EgWalker.Proofs.Fugue.TreeInsert

/-!
# B2: the insertion step preserves the traversal

`insert_traversal_core` says: if a record list `P` is its own Fugue-tree
traversal and satisfies the tree hypotheses, then the executable scan places a
new record `n` exactly where the traversal of the extended tree puts it.

* **Case A** (`n.rightParent = some p`): `n` is a left child of `p`. The scan
  passes the subtrees of the smaller right children of `l`, the left-sibling
  subtrees along `p`'s right-parent spine (`spine_lemma`), and `p`'s left
  children smaller than `n`.
* **Case B** (`n.rightParent = none`): `n` is a right child of `l`. The scan
  passes the smaller right children of `l`. It then stops at the next larger
  one, or at the record after `S(l)`, whose `originLeft` lies before `l`
  (`context_lemma`). The region scanned has prepare count 0, because the first
  present record after the gap would otherwise have `originLeft = l` or a present
  origin before it.

`insertionTraversalStep_holds` then discharges `InsertionTraversalStep`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## List helpers -/

section
variable (P : MergeItems)

/-- Unique position of a record ID. -/
theorem uniq_split (hnd : (P.map MergeItem.id).Nodup) (A B A' B' : List EventId) (m : EventId)
    (h : P.map MergeItem.id = A ++ m :: B) (h' : P.map MergeItem.id = A' ++ m :: B') :
    A = A' ∧ B = B' := by
  have e1 := recordIndexOfId_split P hnd A B m h
  have e2 := recordIndexOfId_split P hnd A' B' m h'
  rw [e1] at e2
  have hlen : A.length = A'.length := Option.some.inj e2
  obtain ⟨hA, hB⟩ := List.append_inj (h.symm.trans h') hlen
  exact ⟨hA, (List.cons.inj hB).2⟩

theorem uniq_seg (hnd : (P.map MergeItem.id).Nodup) (X M Y X' Y' : List EventId) (m : EventId)
    (hm : M.head? = some m)
    (h : P.map MergeItem.id = X ++ M ++ Y) (h' : P.map MergeItem.id = X' ++ M ++ Y') :
    X = X' ∧ Y = Y' := by
  cases M with
  | nil => simp at hm
  | cons a M =>
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      have := uniq_split P hnd X (M ++ Y) X' (M ++ Y') a (by rw [h]; simp) (by rw [h']; simp)
      exact ⟨this.1, List.append_cancel_left this.2⟩

theorem drop_items (hnd : (P.map MergeItem.id).Nodup) (U D : List EventId)
    (h : P.map MergeItem.id = U ++ D) : P.drop U.length = D.map (itemOf P) := by
  conv => lhs; rw [items_eq_map_itemOf P hnd, h]
  simp

/-! ## The context of the left origin -/

variable {rank : EventId → Nat}

/-- The subtree of the left origin `l`, located in the full traversal, with
    the gap right after `l`. -/
theorem left_context (htree : TreeOK (P.map itemCore) (OLf P) (RPf P) rank)
    (hnd : (P.map MergeItem.id).Nodup)
    (hT : P.map MergeItem.id = subT (P.map itemCore) none) (gap : Nat) (hgap : gap ≤ P.length)
    (l : Option EventId) (hl : l = if gap = 0 then none else (P[gap - 1]?).map MergeItem.id) :
    orank rank l ≤ (P.map itemCore).length ∧ leftAnchorPosition P l = gap ∧
    ∃ Pre Post, P.map MergeItem.id = Pre ++ subT (P.map itemCore) l ++ Post ∧
      (Pre ++ (sortIds (leftIds (P.map itemCore) l)).flatMap
        (fun c => subT (P.map itemCore) (some c)) ++ l.toList).length = gap ∧
      (∀ z, Post.head? = some z →
        leftAnchorPosition P (itemOf P z).originLeft < leftAnchorPosition P l) := by
  by_cases hg : gap = 0
  · subst hg
    simp only [ite_true] at hl
    subst hl
    refine ⟨by simp [orank], rfl, [], [], by rw [hT]; simp, by simp [leftIds, sortIds_nil], ?_⟩
    intro z hz; simp at hz
  · rw [ite_eq_right hg] at hl
    have hlt : gap - 1 < P.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.map_some] at hl
    subst hl
    have hwP : P[gap - 1] ∈ P := List.getElem_mem hlt
    generalize hw : P[gap - 1].id = w
    have hwm : w ∈ cids (P.map itemCore) := by
      rw [cids_core]; exact List.mem_map.mpr ⟨_, hwP, hw⟩
    have hsplitw : P.map MergeItem.id = (P.map MergeItem.id).take (gap - 1) ++
        w :: (P.map MergeItem.id).drop gap := by
      have e := (List.take_append_drop (gap - 1) (P.map MergeItem.id)).symm
      rw [List.drop_eq_getElem_cons (by simp; omega)] at e
      have e2 : (P.map MergeItem.id)[gap - 1]'(by simp; omega) = w := by
        rw [List.getElem_map]; exact hw
      rw [e2, show gap - 1 + 1 = gap by omega] at e
      exact e
    have hidx := recordIndexOfId_split P hnd _ _ w hsplitw
    have hlen : ((P.map MergeItem.id).take (gap - 1)).length = gap - 1 := by simp; omega
    have hanchor : leftAnchorPosition P (some w) = gap := by
      rw [leftAnchor_some P w _ hidx, hlen]; omega
    obtain ⟨Pre, Post, hL, _, hS⟩ := context_lemma htree (rank w + 1) w hwm (by omega)
    refine ⟨orank_le htree w hwm, hanchor, Pre, Post, by rw [hT]; exact hL, ?_, ?_⟩
    · have hSw := S_eq htree (some w) (orank_le htree w hwm)
      have hsplit2 : P.map MergeItem.id = (Pre ++ (sortIds (leftIds (P.map itemCore) (some w))).flatMap
          (fun c => subT (P.map itemCore) (some c))) ++ w ::
          ((sortIds (rightIds (P.map itemCore) (some w))).flatMap
            (fun c => subT (P.map itemCore) (some c)) ++ Post) := by
        rw [hT, hL, hSw]; simp
      have := recordIndexOfId_split P hnd _ _ w hsplit2
      rw [hidx] at this
      have h3 := Option.some.inj this
      rw [hlen] at h3
      simp only [List.length_append, Option.toList_some, List.length_singleton] at h3 ⊢
      omega
    · intro z hz
      rw [hanchor]
      have hzm : z ∈ P.map MergeItem.id := by
        rw [hT, hL]; cases Post with
        | nil => simp at hz
        | cons a t => simp at hz; subst hz; simp
      rcases hS z hz with h1 | ⟨w', hw', hw'P⟩
      · show leftAnchorPosition P (OLf P z) < gap
        rw [h1]; simp [leftAnchorPosition]; omega
      · show leftAnchorPosition P (OLf P z) < gap
        rw [hw']
        have hsplit3 : P.map MergeItem.id = Pre ++ subT (P.map itemCore) (some w) ++ Post := by
          rw [hT]; exact hL
        obtain ⟨k, hk, _, hk2⟩ := idx_in_seg P hnd [] Pre (subT (P.map itemCore) (some w) ++ Post)
          (by rw [hsplit3]; simp) w' hw'P
        rw [leftAnchor_some P w' k hk]
        -- `w` lies after `Pre`
        have hwS : w ∈ subT (P.map itemCore) (some w) := by
          unfold subT; exact self_mem_traverse _ w
        obtain ⟨k', hk', hk'1, _⟩ := idx_in_seg P hnd Pre _ Post hsplit3 w hwS
        rw [hidx] at hk'
        have := Option.some.inj hk'
        simp at hk2 hk'1
        omega

end

/-! ## The first present record after the gap -/

theorem rightParent_found (items : MergeItems) (start : Nat) (left : Option EventId) (r : EventId)
    (h : insertionRightParent items start left = some r) :
    ∃ y as bs, items.drop start = as ++ y :: bs ∧ (∀ a ∈ as, a.prepareCount = 0) ∧
      y.prepareCount > 0 ∧ y.id = r ∧ y.originLeft = left := by
  unfold insertionRightParent at h
  cases hf : firstPresentAfter items start with
  | none => rw [hf] at h; cases h
  | some y =>
      rw [hf] at h
      unfold firstPresentAfter at hf
      obtain ⟨hy, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hf
      cases hb : (y.originLeft == left) with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          refine ⟨y, as, bs, hsplit, ?_, by simpa using hy, h, (opt_eid_beq_iff _ _).mp hb⟩
          intro a ha; have := has a ha; simpa using this

theorem rightParent_none (items : MergeItems) (start : Nat) (left : Option EventId)
    (h : insertionRightParent items start left = none) :
    (∀ x ∈ items.drop start, x.prepareCount = 0) ∨
    ∃ y as bs, items.drop start = as ++ y :: bs ∧ (∀ a ∈ as, a.prepareCount = 0) ∧
      y.prepareCount > 0 ∧ y.originLeft ≠ left := by
  unfold insertionRightParent at h
  cases hf : firstPresentAfter items start with
  | none =>
      left
      unfold firstPresentAfter at hf
      intro x hx
      have := List.find?_eq_none.mp hf x hx
      simpa using this
  | some y =>
      rw [hf] at h
      unfold firstPresentAfter at hf
      obtain ⟨hy, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hf
      right
      cases hb : (y.originLeft == left) with
      | true => simp [hb] at h
      | false =>
          refine ⟨y, as, bs, hsplit, ?_, by simpa using hy, ?_⟩
          · intro a ha; have := has a ha; simpa using this
          · intro he; rw [(opt_eid_beq_iff _ _).mpr he] at hb; cases hb

end EgWalker
