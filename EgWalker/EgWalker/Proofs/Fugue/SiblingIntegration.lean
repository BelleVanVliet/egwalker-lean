import EgWalker.InsertionIntegration
import EgWalker.Proofs.Basic.EventIdLemmas

/-!
# Sibling integration: the scan orders concurrent siblings by ID

First step towards `InsertionSwapLaw` via the Fugue-tree interpretation of
record metadata (a record with `rightParent = some r` is a left child of `r`;
otherwise a right child of its `originLeft`).

Records with the same left and right anchors as the new record are
*siblings* of it in that tree. If the records scanned after the gap are such
siblings, concurrent with the new record (prepare count 0) and sorted by
`eventIdLess`, then `scanInsertionGap` inserts the new record **after exactly
the siblings with smaller IDs**, i.e. in ascending ID order. This is the
sibling order the tree-order invariant predicts.

This lemma is about the executable scan alone; it needs no reachability.
The nested case (siblings that already have descendants) is not covered here.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The scan passes over smaller siblings and stops at the first larger
    sibling, a present record, or the end of the list. -/
theorem scan_loop_siblings (L : MergeItems) (n : MergeItem) (left right : Nat)
    (rest : MergeItems)
    (hrest : rest = [] ∨ ∃ c tl, rest = c :: tl ∧
      (c.prepareCount ≠ 0 ∨
        (leftAnchorPosition L c.originLeft = left ∧
         rightAnchorPosition L c.rightParent = right ∧ eventIdLess n.id c.id = true))) :
    ∀ (B : MergeItems) (i fuel : Nat), L.drop i = B ++ rest → B.length ≤ fuel →
      (∀ o ∈ B, o.prepareCount = 0 ∧ leftAnchorPosition L o.originLeft = left ∧
        rightAnchorPosition L o.rightParent = right ∧ eventIdLess o.id n.id = true) →
      scanInsertionGap.loop L n left right fuel i i false = i + B.length := by
  intro B
  induction B with
  | nil =>
      intro i fuel hdrop _ _
      simp only [List.nil_append] at hdrop
      cases fuel with
      | zero => simp [scanInsertionGap.loop]
      | succ f =>
          simp only [scanInsertionGap.loop]
          have hget : L[i]? = rest.head? := by
            rw [← List.head?_drop, hdrop]
          rw [hget]
          rcases hrest with h | ⟨c, tl, hc, hcase⟩
          · subst h; simp
          · subst hc
            simp only [List.head?_cons]
            rcases hcase with hcnt | ⟨hl, hr, hlt⟩
            · have : (c.prepareCount != 0) = true := by simp [hcnt]
              simp [this]
            · by_cases hcnt : c.prepareCount = 0
              · have hne : (c.prepareCount != 0) = false := by simp [hcnt]
                simp [hne, hl, hr, hlt]
              · have : (c.prepareCount != 0) = true := by simp [hcnt]
                simp [this]
  | cons o B ih =>
      intro i fuel hdrop hfuel hB
      obtain ⟨hcnt, hl, hr, hlt⟩ := hB o (List.mem_cons_self ..)
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
          simp only [scanInsertionGap.loop]
          have hget : L[i]? = some o := by
            rw [← List.head?_drop, hdrop]; rfl
          rw [hget]
          have hnlt : eventIdLess n.id o.id = false := eventIdLess_asymm _ _ hlt
          have hne : (o.prepareCount != 0) = false := by simp [hcnt]
          simp only [hne, Bool.false_eq_true, ite_false, hl, hr, Nat.lt_irrefl, decide_false,
            beq_self_eq_true, Bool.true_and, hnlt, ite_true]
          have hdrop' : L.drop (i + 1) = B ++ rest := by
            rw [← List.drop_drop, hdrop]; rfl
          rw [ih (i + 1) f hdrop' (by simp at hfuel; omega)
            (fun o' ho' => hB o' (List.mem_cons_of_mem _ ho'))]
          simp; omega

/-- **Sibling integration.** If the records after the gap `A` are concurrent
    siblings of `n` (prepare count 0, same anchors as `n`), the ones in `B` with
    smaller IDs and then a larger sibling, a present record, or the end, then
    `n` is placed directly after `B`. -/
theorem scanInsertionGap_siblings (L A B rest : MergeItems) (n : MergeItem)
    (hL : L = A ++ B ++ rest)
    (hB : ∀ o ∈ B, o.prepareCount = 0 ∧
      leftAnchorPosition L o.originLeft = leftAnchorPosition L n.originLeft ∧
      rightAnchorPosition L o.rightParent = rightAnchorPosition L n.rightParent ∧
      eventIdLess o.id n.id = true)
    (hrest : rest = [] ∨ ∃ c tl, rest = c :: tl ∧
      (c.prepareCount ≠ 0 ∨
        (leftAnchorPosition L c.originLeft = leftAnchorPosition L n.originLeft ∧
         rightAnchorPosition L c.rightParent = rightAnchorPosition L n.rightParent ∧
         eventIdLess n.id c.id = true))) :
    scanInsertionGap L n A.length = A.length + B.length := by
  unfold scanInsertionGap
  apply scan_loop_siblings L n _ _ rest hrest B A.length
  · rw [hL, List.append_assoc, List.drop_left]
  · rw [hL]; simp
  · exact hB

end EgWalker
