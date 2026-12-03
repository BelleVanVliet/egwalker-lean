import EgWalker.Proofs.Fugue.ReachableTree
import EgWalker.Proofs.Fugue.ScanBlocks

/-!
# B2: subtrees are scan blocks

Bridges the tree layer (ID lists) and the executable scan (record lists and
anchor positions). The main result is `block_shape`: a whole subtree `S(c)`
that lies after the gap, before the right anchor, and consists of
prepare-invisible records, whose root has `originLeft = l`, satisfies
`BlockShape`. The proof uses `ol_in_subtree`, `rp_in_subtree` and `head_ol`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

section
variable (P : MergeItems)

theorem recordIndexOfId_split (hnd : (P.map MergeItem.id).Nodup) (A B : List EventId) (x : EventId)
    (h : P.map MergeItem.id = A ++ x :: B) : recordIndexOfId P x = some A.length := by
  have hlen : P.length = A.length + 1 + B.length := by
    have := congrArg List.length h; simp at this; omega
  have hget : ∀ j (hj : j < P.length), P[j].id = (A ++ x :: B)[j]'(by simp; omega) := by
    intro j hj
    have := congrArg (fun l => l[j]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp; omega)] at this
    exact Option.some.inj this
  have hxA : x ∉ A := by
    intro hm; rw [h] at hnd
    exact (List.nodup_append.mp hnd).2.2 x hm x (List.mem_cons_self ..) rfl
  unfold recordIndexOfId
  rw [List.find?_eq_some_iff_getElem]
  have hAlt : A.length < P.length := by omega
  refine ⟨?_, A.length, by simp; omega, by simp, ?_⟩
  · show (match P[A.length]? with | some item => item.id == x | none => false) = true
    rw [List.getElem?_eq_getElem hAlt]
    show (P[A.length].id == x) = true
    rw [hget _ hAlt, List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact (eid_beq_iff _ _).mpr rfl
  · intro j hj
    have hjA : j < A.length := by simpa using hj
    have hjP : j < P.length := by omega
    simp only [List.getElem_range]
    show (!(match P[j]? with | some item => item.id == x | none => false)) = true
    rw [List.getElem?_eq_getElem hjP]
    show (!(P[j].id == x)) = true
    rw [hget _ hjP, List.getElem_append_left hjA]
    have hne : A[j] ≠ x := fun he => hxA (he ▸ List.getElem_mem hjA)
    cases hb : (A[j] == x)
    · rfl
    · exact absurd ((eid_beq_iff _ _).mp hb) hne

theorem idx_in_seg (hnd : (P.map MergeItem.id).Nodup) (X M Y : List EventId)
    (h : P.map MergeItem.id = X ++ M ++ Y) (x : EventId) (hx : x ∈ M) :
    ∃ k, recordIndexOfId P x = some k ∧ X.length ≤ k ∧ k < X.length + M.length := by
  obtain ⟨M1, M2, rfl⟩ := List.append_of_mem hx
  refine ⟨X.length + M1.length, ?_, by omega, by simp only [List.length_append, List.length_cons]; omega⟩
  have := recordIndexOfId_split P hnd (X ++ M1) (M2 ++ Y) x (by rw [h]; simp)
  simpa using this

theorem items_eq_map_itemOf (hnd : (P.map MergeItem.id).Nodup) :
    P = (P.map MergeItem.id).map (itemOf P) := by
  rw [List.map_map]
  conv => lhs; rw [← List.map_id P]
  apply List.map_congr_left
  intro x hx
  exact (itemOf_mem P hnd x hx).symm

theorem leftAnchor_some (w : EventId) (k : Nat) (h : recordIndexOfId P w = some k) :
    leftAnchorPosition P (some w) = k + 1 := by simp [leftAnchorPosition, h]

theorem rightAnchor_some (r : EventId) (k : Nat) (h : recordIndexOfId P r = some k) :
    rightAnchorPosition P (some r) = k := by simp [rightAnchorPosition, h]

theorem rightAnchor_none : rightAnchorPosition P none = P.length := rfl

variable {rank : EventId → Nat}

/-- **Subtrees are scan blocks.** -/
theorem block_shape (htree : TreeOK (P.map itemCore) (OLf P) (RPf P) rank)
    (hnd : (P.map MergeItem.id).Nodup) (c : EventId) (hc : c ∈ cids (P.map itemCore))
    (X Y : List EventId) (hL : P.map MergeItem.id = X ++ subT (P.map itemCore) (some c) ++ Y)
    (l : Option EventId) (hl : OLf P c = l) (left right : Nat)
    (hleft : leftAnchorPosition P l = left) (hXl : left ≤ X.length)
    (hR : X.length + (subT (P.map itemCore) (some c)).length ≤ right)
    (hcnt : ∀ x ∈ subT (P.map itemCore) (some c), (itemOf P x).prepareCount = 0) :
    BlockShape P left right
      (((sortIds (leftIds (P.map itemCore) (some c))).flatMap
        (fun c => subT (P.map itemCore) (some c))).map (itemOf P))
      (itemOf P c)
      (((sortIds (rightIds (P.map itemCore) (some c))).flatMap
        (fun c => subT (P.map itemCore) (some c))).map (itemOf P)) := by
  have hSeq := S_eq htree (some c) (orank_le htree c hc)
  generalize hA : (sortIds (leftIds (P.map itemCore) (some c))).flatMap
    (fun c => subT (P.map itemCore) (some c)) = A at hSeq ⊢
  generalize hC : (sortIds (rightIds (P.map itemCore) (some c))).flatMap
    (fun c => subT (P.map itemCore) (some c)) = C at hSeq ⊢
  have hSc : subT (P.map itemCore) (some c) = A ++ c :: C := by rw [hSeq]; simp
  have hndS : (subT (P.map itemCore) (some c)).Nodup := by
    have : (P.map MergeItem.id).Nodup := hnd
    rw [hL] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  -- anchors of records inside `S(c)`
  have hin : ∀ w ∈ subT (P.map itemCore) (some c), left < leftAnchorPosition P (some w) := by
    intro w hw
    obtain ⟨k, hk, hk1, _⟩ := idx_in_seg P hnd X _ Y hL w hw
    rw [leftAnchor_some P w k hk]; omega
  have hinR : ∀ r ∈ subT (P.map itemCore) (some c), rightAnchorPosition P (some r) < right := by
    intro r hr
    obtain ⟨k, hk, _, hk2⟩ := idx_in_seg P hnd X _ Y hL r hr
    rw [rightAnchor_some P r k hk]; omega
  have hOLi : ∀ x, (itemOf P x).originLeft = OLf P x := fun _ => rfl
  have hRPi : ∀ x, (itemOf P x).rightParent = RPf P x := fun _ => rfl
  have hmemS : ∀ u, u ∈ A → u ∈ subT (P.map itemCore) (some c) := by intro u hu; rw [hSc]; simp [hu]
  have hmemC : ∀ u, u ∈ C → u ∈ subT (P.map itemCore) (some c) := by intro u hu; rw [hSc]; simp [hu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
    have huS := hmemS u hu
    refine ⟨hcnt u huS, ?_, ?_⟩
    · rw [hOLi]
      rcases ol_in_subtree htree _ (some c) u huS with h1 | ⟨w, hw, hb⟩
      · simp only [baseOL] at h1; rw [h1, hl, hleft]; exact Nat.le_refl _
      · rw [hw]; exact Nat.le_of_lt (hin w (before_mem_left hb))
    · intro heq
      rw [hOLi] at heq
      rcases ol_in_subtree htree _ (some c) u huS with h1 | ⟨w, hw, hb⟩
      · simp only [baseOL] at h1
        have hne : u ≠ c := by
          intro he; subst he
          rw [hSc] at hndS
          exact (List.nodup_append.mp hndS).2.2 u hu u (List.mem_cons_self ..) rfl
        obtain ⟨r, hr, hrS⟩ := rp_in_subtree htree _ c hc u huS hne h1
        rw [hRPi, hr]; exact hinR r hrS
      · rw [hw] at heq; have := hin w (before_mem_left hb); omega
  · intro u hu
    cases hAe : A with
    | nil => rw [hAe] at hu; simp at hu
    | cons a A' =>
        rw [hAe] at hu
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hu
        subst hu
        have hh : (subT (P.map itemCore) (some c)).head? = some a := by rw [hSc, hAe]; rfl
        rw [hOLi, head_ol htree _ (some c) a hh]
        simp only [baseOL]; rw [hl, hleft]
  · exact hcnt c (by rw [hSc]; simp)
  · rw [hOLi, hl, hleft]
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
    refine ⟨hcnt w (hmemC w hw), ?_⟩
    rw [hOLi]
    rw [← hC] at hw
    obtain ⟨b, hb, hwb⟩ := List.mem_flatMap.mp hw
    obtain ⟨_, _, hob⟩ := child_of_right htree.cons (some c) b hb
    have hbsub : ∀ x ∈ subT (P.map itemCore) (some b), x ∈ subT (P.map itemCore) (some c) := by
      intro x hx; apply hmemC; rw [← hC]; exact List.mem_flatMap.mpr ⟨b, hb, hx⟩
    rcases ol_in_subtree htree _ (some b) w hwb with h1 | ⟨w2, hw2, hb2⟩
    · simp only [baseOL] at h1; rw [h1, hob]
      exact hin c (by rw [hSc]; simp)
    · rw [hw2]; exact hin w2 (hbsub w2 (before_mem_left hb2))

end

end EgWalker
