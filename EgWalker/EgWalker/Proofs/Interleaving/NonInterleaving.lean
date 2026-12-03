import EgWalker.Proofs.Fugue.InsertionTraversal

/-!
# Non-interleaving (extension; separate from `StrongListSpec`)

**Property.** Two sets of characters are *not interleaved* in a list if, after
restricting the list to their union, all of one set comes before all of the
other (`NonInterleaved`).

**Tree-level theorem** (`subtrees_nonInterleaved`). Take the final record list
of any successful replay (a Fugue-tree traversal). Let `a` and `b` be two
records, neither in the other's subtree. Then any characters inside `S(a)` and
any characters inside `S(b)` are not interleaved. Subtrees are contiguous
blocks, and two subtrees are nested or disjoint (`subtree_comparable`).

**Causal link** (`subtree_ancestor_causal`). If `u` lies strictly inside
`S(b)`, then `b`'s insertion is in the causal past of `u`'s. So two records
inserted *concurrently* are never in each other's subtrees.

**Main theorem** (`concurrent_subtrees_nonInterleaved`). If `a` and `b` are
concurrent insertions, any characters in their subtrees are not interleaved,
both in the global element order and in the visible document
(`…_visible`).

Passages: for a passage `P` typed consecutively starting with `p₁`, the
characters lie in `S(p₁)` when every passage character's tree parent is its
predecessor (`TreeChain`). Then concurrent passages are not interleaved
(`concurrent_passages_nonInterleaved`). The proof that executable forward
and backward typing *produces* a `TreeChain` is not done here; see
PROOF_AUDIT.md. Randomized evidence: `validation/optimization/NonInterleavingCheck.lean`.

What is *not* claimed: contiguity. Characters of a passage need not be
adjacent, because later edits may insert between them. The randomized check
confirms this.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The causal rank used for final states. -/
def rank' (c : ReplayContext) (sch : EventGraph) (u : EventId) : Nat :=
  rankOf c.merge.items (posIn (sch.map Event.id)) u

/-! ## Definitions -/

/-- `A` and `B` are not interleaved in `order`. -/
def NonInterleaved (order A B : List EventId) : Prop :=
  order.filter (fun x => A.contains x || B.contains x) =
      order.filter (fun x => A.contains x) ++ order.filter (fun x => B.contains x) ∨
  order.filter (fun x => A.contains x || B.contains x) =
      order.filter (fun x => B.contains x) ++ order.filter (fun x => A.contains x)

/-- Tree parent of a record ID. -/
def treePar (OL RP : EventId → Option EventId) (u : EventId) : Option EventId :=
  match RP u with
  | some r => some r
  | none => OL u

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}

theorem desc_parent (h : TreeOK cs OL RP rank) : ∀ f a u, u ∈ traverseC cs f (some a) → u ≠ a →
    ∃ w, treePar OL RP u = some w ∧ w ∈ traverseC cs f (some a) := by
  intro f
  induction f with
  | zero => intro a u hu; simp [traverseC] at hu
  | succ f ih =>
      intro a u hu hne
      have hself : a ∈ traverseC cs (f + 1) (some a) := self_mem_traverse f a
      rw [traverse_succ] at hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp hu
          obtain ⟨_, r, hr, hrc⟩ := child_of_left h.cons (some a) c hc
          cases hr
          have hinf : traverseC cs f (some c) <:+: traverseC cs (f + 1) (some a) := by
            rw [traverse_succ]; exact infix_fm_left (fun c => traverseC cs f (some c)) _ _ _ c hc
          by_cases huc' : u = c
          · subst huc'; exact ⟨a, by simp [treePar, hrc], hself⟩
          · obtain ⟨w, hw, hwm⟩ := ih c u huc huc'
            exact ⟨w, hw, hinf.subset hwm⟩
        · simp at hu; exact absurd hu hne
      · obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp hu
        obtain ⟨_, hrp, hol⟩ := child_of_right h.cons (some a) c hc
        have hinf : traverseC cs f (some c) <:+: traverseC cs (f + 1) (some a) := by
          rw [traverse_succ]; exact infix_fm_right (fun c => traverseC cs f (some c)) _ _ _ c hc
        by_cases huc' : u = c
        · subst huc'; exact ⟨a, by simp [treePar, hrp, hol], hself⟩
        · obtain ⟨w, hw, hwm⟩ := ih c u huc huc'
          exact ⟨w, hw, hinf.subset hwm⟩

theorem treePar_rank (h : TreeOK cs OL RP rank) (u w : EventId) (hu : u ∈ cids cs)
    (hw : treePar OL RP u = some w) : w ∈ cids cs ∧ rank w < rank u := by
  unfold treePar at hw
  cases hr : RP u with
  | some r =>
      rw [hr] at hw; cases hw
      exact ⟨(h.rp_ok u hu _ hr).1, (h.rp_ok u hu _ hr).2.1⟩
  | none => rw [hr] at hw; exact h.ol_ok u hu w hw

/-- **Subtrees are nested or disjoint.** -/
theorem subtree_comparable (h : TreeOK cs OL RP rank) (f : Nat) : ∀ k, ∀ u a b, rank u < k →
    u ∈ cids cs → u ∈ traverseC cs f (some a) → u ∈ traverseC cs f (some b) →
    a ∈ traverseC cs f (some b) ∨ b ∈ traverseC cs f (some a) := by
  intro k
  induction k with
  | zero => intro u a b hk; omega
  | succ k ih =>
      intro u a b hk hu ha hb
      by_cases hua : u = a
      · subst hua; exact Or.inl hb
      · by_cases hub : u = b
        · subst hub; exact Or.inr ha
        · obtain ⟨w, hw, hwa⟩ := desc_parent h f a u ha hua
          obtain ⟨w', hw', hwb⟩ := desc_parent h f b u hb hub
          rw [hw] at hw'; cases hw'
          obtain ⟨hwm, hwr⟩ := treePar_rank h u w hu hw
          exact ih w a b (by omega) hwm hwa hwb

end

/-! ## Contiguous disjoint blocks are ordered -/

theorem disjoint_blocks_ordered (L X Y X' Y' Ma Mb : List EventId)
    (h1 : L = X ++ Ma ++ Y) (h2 : L = X' ++ Mb ++ Y') (hne : Mb ≠ [])
    (hdisj : ∀ x, x ∈ Ma → x ∉ Mb) (hle : X.length ≤ X'.length) :
    ∃ L1 L2, L = L1 ++ L2 ∧ (∀ x ∈ Ma, x ∈ L1) ∧ (∀ x ∈ Mb, x ∈ L2) := by
  refine ⟨X', Mb ++ Y', by rw [h2]; simp, ?_, fun x hx => List.mem_append_left _ hx⟩
  have e : X ++ (Ma ++ Y) = X' ++ (Mb ++ Y') := by rw [← List.append_assoc, ← h1, h2]; simp
  rcases List.append_eq_append_iff.mp e with ⟨t, hX', ht⟩ | ⟨t, hX, _⟩
  · -- `X' = X ++ t` and `Ma ++ Y = t ++ (Mb ++ Y')`
    rcases List.append_eq_append_iff.mp ht with ⟨t2, ht2, _⟩ | ⟨t2, hMa, hMbY⟩
    · intro x hx; rw [hX', ht2]; simp [hx]
    · cases t2 with
      | nil => intro x hx; rw [hX']; simp at hMa; rw [hMa] at hx; exact List.mem_append_right _ hx
      | cons z t2' =>
          exfalso
          cases Mb with
          | nil => exact hne rfl
          | cons m Mb' =>
              simp only [List.cons_append, List.cons.injEq] at hMbY
              apply hdisj m (by rw [hMa, ← hMbY.1]; simp) (List.mem_cons_self ..)
  · -- `X = X' ++ t`: with `|X| ≤ |X'|` this forces `t = []`
    have := congrArg List.length hX
    simp at this
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    simp at hX
    intro x hx; rw [hX] at h1
    exfalso
    have e2 : Ma ++ Y = Mb ++ Y' := by
      have := h1.symm.trans h2; simpa using this
    cases Mb with
    | nil => exact hne rfl
    | cons m Mb' =>
        cases Ma with
        | nil => simp at hx
        | cons a Ma' =>
            simp only [List.cons_append, List.cons.injEq] at e2
            exact hdisj a (List.mem_cons_self ..) (by rw [e2.1]; exact List.mem_cons_self ..)

theorem filter_split (L1 L2 : List EventId) (A B : List EventId)
    (hA : ∀ x ∈ L2, x ∉ A) (hB : ∀ x ∈ L1, x ∉ B) :
    (L1 ++ L2).filter (fun x => A.contains x || B.contains x) =
      (L1 ++ L2).filter (fun x => A.contains x) ++ (L1 ++ L2).filter (fun x => B.contains x) := by
  have e1 : L1.filter (fun x => A.contains x || B.contains x) = L1.filter (fun x => A.contains x) := by
    apply List.filter_congr; intro x hx
    have : B.contains x = false := by
      cases hc : B.contains x
      · rfl
      · exact absurd (mem_of_contains hc) (hB x hx)
    simp [this]
  have e2 : L2.filter (fun x => A.contains x || B.contains x) = L2.filter (fun x => B.contains x) := by
    apply List.filter_congr; intro x hx
    have : A.contains x = false := by
      cases hc : A.contains x
      · rfl
      · exact absurd (mem_of_contains hc) (hA x hx)
    simp [this]
  have e3 : L2.filter (fun x => A.contains x) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro x hx
    cases hc : A.contains x
    · simp
    · exact absurd (mem_of_contains hc) (hA x hx)
  have e4 : L1.filter (fun x => B.contains x) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro x hx
    cases hc : B.contains x
    · simp
    · exact absurd (mem_of_contains hc) (hB x hx)
  simp only [List.filter_append, e1, e2, e3, e4, List.append_nil, List.nil_append]

theorem nonInterleaved_of_split (L : List EventId) (hnd : L.Nodup) (A B Ma Mb : List EventId)
    (L1 L2 : List EventId) (hL : L = L1 ++ L2) (hMa : ∀ x ∈ Ma, x ∈ L1) (hMb : ∀ x ∈ Mb, x ∈ L2)
    (hA : ∀ x ∈ A, x ∈ L → x ∈ Ma) (hB : ∀ x ∈ B, x ∈ L → x ∈ Mb) :
    L.filter (fun x => A.contains x || B.contains x) =
      L.filter (fun x => A.contains x) ++ L.filter (fun x => B.contains x) := by
  subst hL
  apply filter_split
  · intro x hx hxA
    have := hMa x (hA x hxA (List.mem_append_right _ hx))
    exact (List.nodup_append.mp hnd).2.2 x this x hx rfl
  · intro x hx hxB
    have := hMb x (hB x hxB (List.mem_append_left _ hx))
    exact (List.nodup_append.mp hnd).2.2 x hx x this rfl

/-! ## Non-interleaving of incomparable subtrees -/

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}

/-- **Incomparable subtrees are not interleaved** in the traversal. -/
theorem subtrees_nonInterleaved (h : TreeOK cs OL RP rank) (hnd : (subT cs none).Nodup)
    (a b : EventId)
    (ha : a ∈ cids cs) (hb : b ∈ cids cs)
    (hab : a ∉ subT cs (some b)) (hba : b ∉ subT cs (some a))
    (A B : List EventId) (hA : ∀ x ∈ A, x ∈ subT cs none → x ∈ subT cs (some a))
    (hB : ∀ x ∈ B, x ∈ subT cs none → x ∈ subT cs (some b)) :
    NonInterleaved (subT cs none) A B := by
  obtain ⟨Pa, Qa, hLa, -, -⟩ := context_lemma h (rank a + 1) a ha (by omega)
  obtain ⟨Pb, Qb, hLb, -, -⟩ := context_lemma h (rank b + 1) b hb (by omega)
  have hdisj : ∀ x, x ∈ subT cs (some a) → x ∉ subT cs (some b) := by
    intro x hxa hxb
    have hxm : x ∈ cids cs := by
      rcases sub_rank h _ a x hxa with rfl | ⟨hm, _⟩
      · exact ha
      · exact hm
    rcases subtree_comparable h (cs.length + 1) (rank x + 1) x a b (by omega) hxm hxa hxb with h1 | h1
    · exact hab h1
    · exact hba h1
  have hneA : subT cs (some a) ≠ [] := by
    intro he; have := self_mem_traverse (cs := cs) cs.length a; unfold subT at he; rw [he] at this; simp at this
  have hneB : subT cs (some b) ≠ [] := by
    intro he; have := self_mem_traverse (cs := cs) cs.length b; unfold subT at he; rw [he] at this; simp at this
  by_cases hle : Pa.length ≤ Pb.length
  · obtain ⟨L1, L2, hL, h1, h2⟩ := disjoint_blocks_ordered _ _ _ _ _ _ _ hLa hLb hneB hdisj hle
    left
    exact nonInterleaved_of_split _ hnd A B _ _ L1 L2 hL h1 h2 hA hB
  · obtain ⟨L1, L2, hL, h1, h2⟩ := disjoint_blocks_ordered _ _ _ _ _ _ _ hLb hLa hneA
      (fun x hx hxa => hdisj x hxa hx) (by omega)
    right
    have := nonInterleaved_of_split _ hnd B A _ _ L1 L2 hL h1 h2 hB hA
    rw [← this]
    apply List.filter_congr; intro x _; cases A.contains x <;> cases B.contains x <;> rfl

end

/-! ## Subtree transitivity and chains -/

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}

theorem subT_trans (h : TreeOK cs OL RP rank) : ∀ k, ∀ a, cs.length + 1 - orank rank (some a) < k →
    orank rank (some a) ≤ cs.length →
    ∀ x ∈ subT cs (some a), ∀ u ∈ subT cs (some x), u ∈ subT cs (some a) := by
  intro k
  induction k with
  | zero => intro a hk; omega
  | succ k ih =>
      intro a hk hle x hx u hu
      by_cases hxa : x = a
      · subst hxa; exact hu
      · have hSa := S_eq h (some a) hle
        rw [hSa] at hx ⊢
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
            obtain ⟨_, hlt, hcle⟩ := child_rank h (some a) c (Or.inl hc)
            have := ih c (by omega) hcle x hxc u hu
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, this⟩))
          · simp at hx; exact absurd hx hxa
        · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
          obtain ⟨_, hlt, hcle⟩ := child_rank h (some a) c (Or.inr hc)
          have := ih c (by omega) hcle x hxc u hu
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, this⟩)

/-- A record is in the subtree of its tree parent. -/
theorem child_mem_subT (h : TreeOK cs OL RP rank) (x y : EventId) (hy : y ∈ cids cs)
    (hp : treePar OL RP y = some x) : y ∈ subT cs (some x) := by
  have hx : x ∈ cids cs := (treePar_rank h y x hy hp).1
  rw [S_eq h (some x) (orank_le h x hx)]
  unfold treePar at hp
  cases hr : RP y with
  | some r =>
      rw [hr] at hp; cases hp
      have : y ∈ sortIds (leftIds cs (some x)) :=
        (mem_sortIds _ _).mpr ((mem_leftIds h.cons x y).mpr ⟨hy, hr⟩)
      have hyy : y ∈ subT cs (some y) := by unfold subT; exact self_mem_traverse _ y
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, this, hyy⟩))
  | none =>
      rw [hr] at hp
      have : y ∈ sortIds (rightIds cs (some x)) :=
        (mem_sortIds _ _).mpr ((mem_rightIds h.cons (some x) y).mpr ⟨hy, hr, hp⟩)
      have hyy : y ∈ subT cs (some y) := by unfold subT; exact self_mem_traverse _ y
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, this, hyy⟩)

/-- A passage at the tree level: each record's tree parent is its predecessor. -/
def TreeChain (OL RP : EventId → Option EventId) : List EventId → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => treePar OL RP y = some x ∧ TreeChain OL RP (y :: rest)

theorem chain_in_subT (h : TreeOK cs OL RP rank) (a : EventId) (ha : a ∈ cids cs) :
    ∀ (P : List EventId) (x : EventId), x ∈ subT cs (some a) → TreeChain OL RP (x :: P) →
      (∀ y ∈ P, y ∈ cids cs) → ∀ y ∈ x :: P, y ∈ subT cs (some a) := by
  intro P
  induction P with
  | nil => intro x hx _ _ y hy; simp at hy; subst hy; exact hx
  | cons z P ih =>
      intro x hx hc hP y hy
      obtain ⟨hzx, hc'⟩ := hc
      have hzm := hP z (List.mem_cons_self ..)
      have hz : z ∈ subT cs (some a) :=
        subT_trans h (cs.length + 2) a (by simp [orank]; omega) (orank_le h a ha) x hx z
          (child_mem_subT h x z hzm hzx)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih z hz hc' (fun w hw => hP w (List.mem_cons_of_mem _ hw)) y hy

end

/-! ## The final state of a replay -/

/-- Tree facts for the final record list of a successful replay. -/
theorem final_tree (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hc : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) :
    TreeOK (c.merge.items.map itemCore) (OLf c.merge.items) (RPf c.merge.items)
        (rankOf c.merge.items (posIn (sch.map Event.id))) ∧
      (c.merge.items.map MergeItem.id).Nodup ∧
      c.merge.items.map MergeItem.id = subT (c.merge.items.map itemCore) none := by
  have ht := topoOrder_of_schedule G sch hsch
  have hnd : (c.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G sch emptyReplayContext c empty_unique_merge_ids hc
  refine ⟨treeOK_of _ hnd (keys_all G sch c hvalid ht hc) _
    (origins_earlier_gen G sch sch [] c hvalid ht (by simp) hc), hnd, ?_⟩
  have := traversalInvariant_of_step insertionTraversalStep_holds G sch c hvalid ht hc
  rw [this]; unfold subT; rw [List.length_map]

/-- **Tree ancestors are causal predecessors.** -/
theorem subtree_ancestor_causal (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hc : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) (b : EventId) :
    ∀ k, ∀ u, rank' c sch u < k → u ∈ c.merge.items.map MergeItem.id →
      u ∈ subT (c.merge.items.map itemCore) (some b) → u ≠ b →
      ∃ eu ∈ G, eu.id = u ∧ b ∈ parentVersionIds G eu := by
  obtain ⟨htree, hnd, _⟩ := final_tree G hvalid sch hsch c hc
  have ht := topoOrder_of_schedule G sch hsch
  have ho := originsCausal_prefix G sch hvalid ht sch [] [] emptyReplayContext c (by simp) rfl
    (walkInvariant_empty G) (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hc
  have happ : c.applied = sch := (replayFold_prefix_shape G sch c hc).1
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
      intro u hk hu hub hne
      obtain ⟨w, hw, hwb⟩ := desc_parent htree _ b u hub hne
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨eu, heu, heuid, hl, hr⟩ := ho x hx
      rw [happ] at heu
      have heuG := ht.sub eu heu
      have hwV : w ∈ parentVersionIds G eu := by
        unfold treePar at hw
        simp only [OLf, RPf, itemOf_mem _ hnd x hx] at hw
        cases hrx : x.rightParent with
        | some r => rw [hrx] at hw; cases hw; exact hr _ hrx
        | none => rw [hrx] at hw; exact hl _ hw
      refine ⟨eu, heuG, heuid, ?_⟩
      by_cases hwb' : w = b
      · rw [← hwb']; exact hwV
      · have hwm : w ∈ cids (c.merge.items.map itemCore) :=
          (treePar_rank htree x.id w (by rw [cids_core]; exact hu) hw).1
        have hwr := (treePar_rank htree x.id w (by rw [cids_core]; exact hu) hw).2
        obtain ⟨ew, hew, hewid, hbw⟩ := ih w (by unfold rank' at hk ⊢; omega)
          (by rw [← cids_core]; exact hwm) hwb hwb'
        apply causalClosureIds_trans G hvalid.2.1 eu.parents ew hew
        · rw [hewid]; exact hwV
        · exact hbw

/-- **Non-interleaving of concurrent subtrees** in the global element order. -/
theorem concurrent_subtrees_nonInterleaved (G : EventGraph) (hvalid : StructurallyValid G)
    (s : MergeState) (hs : replayEgWalkerState G = some s) (a b : EventId)
    (ha : a ∈ s.items.map MergeItem.id) (hb : b ∈ s.items.map MergeItem.id) (hab : a ≠ b)
    (hconc : ∀ e ∈ G, (e.id = a → b ∉ parentVersionIds G e) ∧ (e.id = b → a ∉ parentVersionIds G e))
    (A B : List EventId)
    (hA : ∀ x ∈ A, x ∈ s.items.map MergeItem.id → x ∈ subT (s.items.map itemCore) (some a))
    (hB : ∀ x ∈ B, x ∈ s.items.map MergeItem.id → x ∈ subT (s.items.map itemCore) (some b)) :
    NonInterleaved (s.items.map MergeItem.id) A B := by
  unfold replayEgWalkerState at hs
  cases hsch : topologicalEvents G with
  | none => simp [hsch] at hs
  | some sch =>
      cases hf : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext with
      | none => simp [hsch, hf] at hs
      | some c =>
          simp [hsch, hf] at hs
          subst hs
          have hf' : sch.foldlM (replayOneEvent G) emptyReplayContext = some c := hf
          obtain ⟨htree, hnd, htrav⟩ := final_tree G hvalid sch hsch c hf'
          have notIn : ∀ x y, x ∈ c.merge.items.map MergeItem.id → x ≠ y →
              x ∈ subT (c.merge.items.map itemCore) (some y) →
              ∃ ex ∈ G, ex.id = x ∧ y ∈ parentVersionIds G ex := by
            intro x y hx hxy hxs
            exact subtree_ancestor_causal G hvalid sch hsch c hf' y (rank' c sch x + 1) x
              (by omega) hx hxs hxy
          rw [htrav]
          apply subtrees_nonInterleaved htree (by rw [← htrav]; exact hnd) a b
            (by rw [cids_core]; exact ha) (by rw [cids_core]; exact hb)
          · intro hin
            obtain ⟨ex, hex, hexid, hbV⟩ := notIn a b ha hab hin
            exact (hconc ex hex).1 hexid hbV
          · intro hin
            obtain ⟨ex, hex, hexid, haV⟩ := notIn b a hb (Ne.symm hab) hin
            exact (hconc ex hex).2 hexid haV
          · intro x hx hxL; rw [← htrav] at hxL; exact hA x hx hxL
          · intro x hx hxL; rw [← htrav] at hxL; exact hB x hx hxL

theorem nonInterleaved_filter (L A B : List EventId) (p : EventId → Bool)
    (h : NonInterleaved L A B) : NonInterleaved (L.filter p) A B := by
  unfold NonInterleaved at h ⊢
  have key : ∀ q : EventId → Bool, (L.filter p).filter q = (L.filter q).filter p := by
    intro q; rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr; intro x _; cases p x <;> cases q x <;> rfl
  rw [key (fun x => A.contains x || B.contains x), key (fun x => A.contains x),
    key (fun x => B.contains x)]
  rcases h with h | h
  · left; rw [h, List.filter_append]
  · right; rw [h, List.filter_append]

/-- **Non-interleaving of concurrent passages.** If two passages are tree
    chains rooted at concurrent insertions, their characters are not
    interleaved in the global order, nor in the visible document. -/
theorem concurrent_passages_nonInterleaved (G : EventGraph) (hvalid : StructurallyValid G)
    (s : MergeState) (hs : replayEgWalkerState G = some s) (a b : EventId) (P Q : List EventId)
    (hP : TreeChain (OLf s.items) (RPf s.items) (a :: P))
    (hQ : TreeChain (OLf s.items) (RPf s.items) (b :: Q))
    (hPm : ∀ y ∈ a :: P, y ∈ s.items.map MergeItem.id)
    (hQm : ∀ y ∈ b :: Q, y ∈ s.items.map MergeItem.id) (hab : a ≠ b)
    (hconc : ∀ e ∈ G, (e.id = a → b ∉ parentVersionIds G e) ∧ (e.id = b → a ∉ parentVersionIds G e)) :
    NonInterleaved (s.items.map MergeItem.id) (a :: P) (b :: Q) ∧
      NonInterleaved (effectTaggedDocument s.items |>.map Prod.fst) (a :: P) (b :: Q) := by
  have hglob : NonInterleaved (s.items.map MergeItem.id) (a :: P) (b :: Q) := by
    unfold replayEgWalkerState at hs
    cases hsch : topologicalEvents G with
    | none => simp [hsch] at hs
    | some sch =>
        cases hf : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext with
        | none => simp [hsch, hf] at hs
        | some c =>
            have hs' := hs
            simp [hsch, hf] at hs'
            subst hs'
            have hf' : sch.foldlM (replayOneEvent G) emptyReplayContext = some c := hf
            obtain ⟨htree, _, _⟩ := final_tree G hvalid sch hsch c hf'
            have ha' : a ∈ cids (c.merge.items.map itemCore) := by
              rw [cids_core]; exact hPm a (List.mem_cons_self ..)
            have hb' : b ∈ cids (c.merge.items.map itemCore) := by
              rw [cids_core]; exact hQm b (List.mem_cons_self ..)
            have haS : a ∈ subT (c.merge.items.map itemCore) (some a) := by
              unfold subT; exact self_mem_traverse _ a
            have hbS : b ∈ subT (c.merge.items.map itemCore) (some b) := by
              unfold subT; exact self_mem_traverse _ b
            apply concurrent_subtrees_nonInterleaved G hvalid c.merge hs a b
              (hPm a (List.mem_cons_self ..)) (hQm b (List.mem_cons_self ..)) hab hconc
            · intro x hx _
              exact chain_in_subT htree a ha' P a haS hP
                (fun y hy => by rw [cids_core]; exact hPm y (List.mem_cons_of_mem _ hy)) x hx
            · intro x hx _
              exact chain_in_subT htree b hb' Q b hbS hQ
                (fun y hy => by rw [cids_core]; exact hQm y (List.mem_cons_of_mem _ hy)) x hx
  refine ⟨hglob, ?_⟩
  have hnd : (s.items.map MergeItem.id).Nodup := by
    unfold replayEgWalkerState at hs
    cases hsch : topologicalEvents G with
    | none => simp [hsch] at hs
    | some sch =>
        cases hf : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext with
        | none => simp [hsch, hf] at hs
        | some c =>
            simp [hsch, hf] at hs
            subst hs
            exact unique_merge_ids_fold G sch emptyReplayContext c empty_unique_merge_ids hf
  have hvis : (effectTaggedDocument s.items).map Prod.fst =
      (s.items.map MergeItem.id).filter (fun x => (itemOf s.items x).effectVisible) := by
    unfold effectTaggedDocument
    rw [List.map_map, List.filter_map]
    have : (s.items.filter ((fun x => (itemOf s.items x).effectVisible) ∘ MergeItem.id)) =
        s.items.filter visibleInEffect := by
      apply List.filter_congr; intro x hx
      simp only [Function.comp, visibleInEffect, itemOf_mem s.items hnd x hx]
    rw [this]; rfl
  rw [hvis]
  exact nonInterleaved_filter _ _ _ _ hglob

end EgWalker
