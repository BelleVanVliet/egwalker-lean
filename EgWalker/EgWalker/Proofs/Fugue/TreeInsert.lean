import EgWalker.Proofs.Fugue.TreeStructure

/-!
# B2: adding a leaf to the Fugue tree

Let `cs' = nc :: cs` add a fresh core `nc` (ID `n`), whose tree parent is
`Q` (`rightParent` if set, else `originLeft`). Then:

* `treeOK_insert`: the hypotheses of `TreeStructure` carry over to `cs'`, with `n` given the top rank.
* `traverse_unchanged`: subtrees that do not contain `Q` are unchanged.
* `replacement`: the full traversal changes only inside `S(Q)`:
  `S none = X ++ S Q ++ Y` and `S' none = X ++ S' Q ++ Y`.
* `S'_Q_left` / `S'_Q_right`: `S'(Q)` is `S(Q)` with `n` inserted among `Q`'s
  left (resp. right) children in ID order.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}
variable (nc : Core)

def treeParent (c : Core) : Option EventId :=
  match coreRP c with
  | some r => some r
  | none => coreOL c

def OLx (OL : EventId → Option EventId) (nc : Core) (x : EventId) : Option EventId :=
  if x = nc.1 then coreOL nc else OL x
def RPx (RP : EventId → Option EventId) (nc : Core) (x : EventId) : Option EventId :=
  if x = nc.1 then coreRP nc else RP x
def rankx (rank : EventId → Nat) (cs : List Core) (nc : Core) (x : EventId) : Nat :=
  if x = nc.1 then cs.length else rank x

/-- Freshness and origin conditions for the new core. -/
structure NewLeaf (cs : List Core) (OL : EventId → Option EventId) (nc : Core) : Prop where
  fresh : nc.1 ∉ cids cs
  rp : ∀ r, coreRP nc = some r → r ∈ cids cs ∧ OL r = coreOL nc
  ol : ∀ w, coreOL nc = some w → w ∈ cids cs

theorem ne_of_mem_of_fresh {x : EventId} (hx : x ∈ cids cs) (hn : nc.1 ∉ cids cs) : x ≠ nc.1 :=
  fun h => hn (h ▸ hx)

theorem treeOK_insert (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc) :
    TreeOK (nc :: cs) (OLx OL nc) (RPx RP nc) (rankx rank cs nc) where
  cons := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [OLx, RPx]
    · have hne := ne_of_mem_of_fresh nc (List.mem_map.mpr ⟨c, hc, rfl⟩) hn.fresh
      simp only [OLx, RPx, hne, ite_false]; exact h.cons c hc
  nodup := by
    show (nc.1 :: cids cs).Nodup
    exact List.nodup_cons.mpr ⟨hn.fresh, h.nodup⟩
  rank_lt := by
    intro x hx
    change x ∈ nc.1 :: cids cs at hx
    simp only [rankx, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · rw [ite_eq_right (ne_of_mem_of_fresh nc hx hn.fresh)]; have := h.rank_lt x hx; omega
  rp_ok := by
    intro x hx r hr
    change x ∈ nc.1 :: cids cs at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [RPx, ite_true] at hr
      obtain ⟨hrm, hrol⟩ := hn.rp r hr
      have hne := ne_of_mem_of_fresh nc hrm hn.fresh
      refine ⟨List.mem_cons_of_mem _ hrm, ?_, ?_⟩
      · simp only [rankx, hne, ite_false, ite_true]; exact h.rank_lt r hrm
      · simp only [OLx, hne, ite_false, ite_true]; exact hrol
    · have hne := ne_of_mem_of_fresh nc hx hn.fresh
      simp only [RPx, hne, ite_false] at hr
      obtain ⟨hrm, hrr, hrol⟩ := h.rp_ok x hx r hr
      have hne' := ne_of_mem_of_fresh nc hrm hn.fresh
      refine ⟨List.mem_cons_of_mem _ hrm, ?_, ?_⟩
      · simp only [rankx, hne, hne', ite_false]; exact hrr
      · simp only [OLx, hne, hne', ite_false]; exact hrol
  ol_ok := by
    intro x hx w hw
    change x ∈ nc.1 :: cids cs at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [OLx, ite_true] at hw
      have hwm := hn.ol w hw
      have hne := ne_of_mem_of_fresh nc hwm hn.fresh
      refine ⟨List.mem_cons_of_mem _ hwm, ?_⟩
      simp only [rankx, hne, ite_false, ite_true]; exact h.rank_lt w hwm
    · have hne := ne_of_mem_of_fresh nc hx hn.fresh
      simp only [OLx, hne, ite_false] at hw
      obtain ⟨hwm, hwr⟩ := h.ol_ok x hx w hw
      have hne' := ne_of_mem_of_fresh nc hwm hn.fresh
      refine ⟨List.mem_cons_of_mem _ hwm, ?_⟩
      simp only [rankx, hne, hne', ite_false]; exact hwr

theorem leftIds_cons (p : Option EventId) :
    leftIds (nc :: cs) p =
      (match p with
       | none => []
       | some r => if coreRP nc = some r then nc.1 :: leftIds cs (some r) else leftIds cs (some r)) := by
  cases p with
  | none => rfl
  | some r =>
      simp only [leftIds, List.filter_cons]
      by_cases h : coreRP nc = some r
      · rw [ite_eq_left ((opt_eid_beq_iff _ _).mpr h), ite_eq_left h]; rfl
      · have : (coreRP nc == some r) = false := by
          cases hb : (coreRP nc == some r)
          · rfl
          · exact absurd ((opt_eid_beq_iff _ _).mp hb) h
        rw [this, ite_eq_right h]; rfl

theorem rightIds_cons (p : Option EventId) :
    rightIds (nc :: cs) p =
      if coreRP nc = none ∧ coreOL nc = p then nc.1 :: rightIds cs p else rightIds cs p := by
  simp only [rightIds, List.filter_cons]
  by_cases h : coreRP nc = none ∧ coreOL nc = p
  · rw [ite_eq_left (by rw [Bool.and_eq_true, opt_eid_beq_iff, opt_eid_beq_iff]; exact h), ite_eq_left h]; rfl
  · have : (coreRP nc == none && coreOL nc == p) = false := by
      cases hb : (coreRP nc == none && coreOL nc == p)
      · rfl
      · rw [Bool.and_eq_true, opt_eid_beq_iff, opt_eid_beq_iff] at hb; exact absurd hb h
    rw [this, ite_eq_right h]; rfl

theorem children_same (p : Option EventId) (hp : p ≠ treeParent nc) :
    leftIds (nc :: cs) p = leftIds cs p ∧ rightIds (nc :: cs) p = rightIds cs p := by
  constructor
  · rw [leftIds_cons]
    cases p with
    | none => rfl
    | some r =>
        simp only
        rw [ite_eq_right]
        intro h; apply hp; simp [treeParent, h]
  · rw [rightIds_cons, ite_eq_right]
    rintro ⟨h1, h2⟩; apply hp; simp [treeParent, h1, h2]

theorem self_mem_traverse (f : Nat) (c : EventId) : c ∈ traverseC cs (f + 1) (some c) := by
  rw [traverse_succ]; simp

/-- **Unchanged subtrees.** -/
theorem traverse_unchanged : ∀ f p, p ≠ treeParent nc →
    (∀ x ∈ traverseC cs f p, some x ≠ treeParent nc) →
    traverseC (nc :: cs) f p = traverseC cs f p := by
  intro f
  induction f with
  | zero => intro p _ _; rfl
  | succ f ih =>
      intro p hp hx
      rw [traverse_succ, traverse_succ, (children_same nc p hp).1, (children_same nc p hp).2]
      have key : ∀ c, (c ∈ sortIds (leftIds cs p) ∨ c ∈ sortIds (rightIds cs p)) →
          traverseC (nc :: cs) f (some c) = traverseC cs f (some c) := by
        intro c hc
        have hinf : traverseC cs f (some c) <:+: traverseC cs (f + 1) p := by
          rw [traverse_succ]
          rcases hc with hc | hc
          · exact infix_fm_left (fun c => traverseC cs f (some c)) _ _ _ c hc
          · exact infix_fm_right (fun c => traverseC cs f (some c)) _ _ _ c hc
        cases f with
        | zero => rfl
        | succ f' =>
            apply ih (some c)
            · exact hx c (hinf.subset (self_mem_traverse f' c))
            · intro x hxm; exact hx x (hinf.subset hxm)
      rw [flatMap_congr' _ _ _ (fun c hc => key c (Or.inl hc)),
        flatMap_congr' (sortIds (rightIds cs p)) _ _ (fun c hc => key c (Or.inr hc))]

theorem subT_cons_eq (h : TreeOK cs OL RP rank) (p : Option EventId)
    (hp : orank rank p ≤ cs.length) :
    traverseC cs (cs.length + 2) p = subT cs p := by
  unfold subT
  exact (traverse_stable h (cs.length + 1) p hp (by omega)).symm

/-- Subtrees not containing the new leaf's parent are unchanged at stable fuel. -/
theorem subT_unchanged (h : TreeOK cs OL RP rank) (p : Option EventId)
    (hp : orank rank p ≤ cs.length) (hpQ : p ≠ treeParent nc)
    (hx : ∀ x ∈ subT cs p, some x ≠ treeParent nc) :
    subT (nc :: cs) p = subT cs p := by
  have e1 : subT (nc :: cs) p = traverseC (nc :: cs) (cs.length + 2) p := rfl
  rw [e1, traverse_unchanged nc _ p hpQ (by rw [subT_cons_eq h p hp]; exact hx),
    subT_cons_eq h p hp]

/-- **Replacement.** Inside any subtree containing `Q`, only `S(Q)` changes. -/
theorem replacement (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc) : ∀ k, ∀ p,
    cs.length + 1 - orank rank p < k → orank rank p ≤ cs.length →
    (p = treeParent nc ∨ ∃ qq, treeParent nc = some qq ∧ qq ∈ subT cs p) →
    (subT cs p).Nodup →
    ∃ X Y, subT cs p = X ++ subT cs (treeParent nc) ++ Y ∧
      subT (nc :: cs) p = X ++ subT (nc :: cs) (treeParent nc) ++ Y := by
  have h' := treeOK_insert nc h hn
  intro k
  induction k with
  | zero => intro p hk; omega
  | succ k ih =>
      intro p hk hp hQ hnd
      by_cases hpq : p = treeParent nc
      · exact ⟨[], [], by rw [hpq]; simp, by rw [hpq]; simp⟩
      · obtain ⟨qq, hQq, hqq⟩ := hQ.resolve_left hpq
        have hp' : orank (rankx rank cs nc) p ≤ (nc :: cs).length := by
          cases p with
          | none => simp [orank]
          | some y =>
              simp only [orank] at hp ⊢
              simp only [rankx, List.length_cons]
              split <;> omega
        have eS := S_eq h p hp
        have eS' := S_eq h' p hp'
        rw [(children_same nc p hpq).1, (children_same nc p hpq).2] at eS'
        -- children not containing `qq` are unchanged
        have unch : ∀ c, (c ∈ sortIds (leftIds cs p) ∨ c ∈ sortIds (rightIds cs p)) →
            qq ∉ subT cs (some c) → subT (nc :: cs) (some c) = subT cs (some c) := by
          intro c hc hqc
          obtain ⟨hcm, _, hle⟩ := child_rank h p c hc
          apply subT_unchanged nc h (some c) hle
          · rw [hQq]; intro he; cases he
            exact hqc (by unfold subT; exact self_mem_traverse _ _)
          · intro x hx he; rw [hQq] at he; cases he; exact hqc hx
        have hqp : ∀ pp, p = some pp → pp ≠ qq := by
          intro pp hpp he; subst he; exact hpq (by rw [hpp, hQq])
        rw [eS] at hqq hnd
        rcases List.mem_append.mp hqq with hqq | hqq
        · rcases List.mem_append.mp hqq with hqq | hqq
          · obtain ⟨c0, hc0, hqc0⟩ := List.mem_flatMap.mp hqq
            obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hc0
            obtain ⟨_, hlt, hle⟩ := child_rank h p c0 (Or.inl hc0)
            rw [hsplit] at hnd eS eS'
            simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at hnd eS eS'
            have hnd0 : (subT cs (some c0)).Nodup :=
              (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
            obtain ⟨X0, Y0, hX0, hY0⟩ := ih (some c0) (by omega) hle
              (Or.inr ⟨qq, hQq, hqc0⟩) hnd0
            have hd1 := disj_app hnd
            have hnd2 := (List.nodup_append.mp hnd).2.1
            have hd2 := disj_app hnd2
            have e1 : l1.flatMap (fun c => subT (nc :: cs) (some c)) =
                l1.flatMap (fun c => subT cs (some c)) := by
              apply flatMap_congr'; intro c hc
              apply unch c (Or.inl (by rw [hsplit]; simp [hc]))
              intro hq; exact hd1 _ (List.mem_flatMap.mpr ⟨c, hc, hq⟩) (by simp [hqc0])
            have e2 : l2.flatMap (fun c => subT (nc :: cs) (some c)) =
                l2.flatMap (fun c => subT cs (some c)) := by
              apply flatMap_congr'; intro c hc
              apply unch c (Or.inl (by rw [hsplit]; simp [hc]))
              intro hq; exact hd2 _ hqc0 (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hq⟩))
            have e3 : (sortIds (rightIds cs p)).flatMap (fun c => subT (nc :: cs) (some c)) =
                (sortIds (rightIds cs p)).flatMap (fun c => subT cs (some c)) := by
              apply flatMap_congr'; intro c hc
              apply unch c (Or.inr hc)
              intro hq; exact hd2 _ hqc0 (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hq⟩)))
            refine ⟨l1.flatMap (fun c => subT cs (some c)) ++ X0,
              Y0 ++ (l2.flatMap (fun c => subT cs (some c)) ++ (p.toList ++
                (sortIds (rightIds cs p)).flatMap (fun c => subT cs (some c)))), ?_, ?_⟩
            · rw [eS, hX0]; simp
            · rw [eS', e1, e2, e3, hY0]; simp
          · cases p with
            | none => simp at hqq
            | some pp => simp at hqq; exact absurd hqq.symm (hqp pp rfl)
        · obtain ⟨c0, hc0, hqc0⟩ := List.mem_flatMap.mp hqq
          obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hc0
          obtain ⟨_, hlt, hle⟩ := child_rank h p c0 (Or.inr hc0)
          rw [hsplit] at hnd eS eS'
          simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at hnd eS eS'
          have hd1 := disj_app hnd
          have hnd2 := (List.nodup_append.mp hnd).2.1
          have hd2 := disj_app hnd2
          have hnd3 := (List.nodup_append.mp hnd2).2.1
          have hd3 := disj_app hnd3
          have hnd4 := (List.nodup_append.mp hnd3).2.1
          have hd4 := disj_app hnd4
          have hnd0 : (subT cs (some c0)).Nodup := (List.nodup_append.mp hnd4).1
          obtain ⟨X0, Y0, hX0, hY0⟩ := ih (some c0) (by omega) hle
            (Or.inr ⟨qq, hQq, hqc0⟩) hnd0
          have e0 : (sortIds (leftIds cs p)).flatMap (fun c => subT (nc :: cs) (some c)) =
              (sortIds (leftIds cs p)).flatMap (fun c => subT cs (some c)) := by
            apply flatMap_congr'; intro c hc
            apply unch c (Or.inl hc)
            intro hq; exact hd1 _ (List.mem_flatMap.mpr ⟨c, hc, hq⟩) (by simp [hqc0])
          have e1 : l1.flatMap (fun c => subT (nc :: cs) (some c)) =
              l1.flatMap (fun c => subT cs (some c)) := by
            apply flatMap_congr'; intro c hc
            apply unch c (Or.inr (by rw [hsplit]; simp [hc]))
            intro hq; exact hd3 _ (List.mem_flatMap.mpr ⟨c, hc, hq⟩) (by simp [hqc0])
          have e2 : l2.flatMap (fun c => subT (nc :: cs) (some c)) =
              l2.flatMap (fun c => subT cs (some c)) := by
            apply flatMap_congr'; intro c hc
            apply unch c (Or.inr (by rw [hsplit]; simp [hc]))
            intro hq; exact hd4 _ hqc0 (List.mem_flatMap.mpr ⟨c, hc, hq⟩)
          refine ⟨(sortIds (leftIds cs p)).flatMap (fun c => subT cs (some c)) ++ (p.toList ++
              (l1.flatMap (fun c => subT cs (some c)) ++ X0)),
            Y0 ++ l2.flatMap (fun c => subT cs (some c)), ?_, ?_⟩
          · rw [eS, hX0]; simp
          · rw [eS', e0, e1, e2, hY0]; simp

end

/-! ## The new parent subtree -/

theorem insertById_split (x : EventId) : ∀ l : List EventId, x ∉ l →
    insertById x l = l.takeWhile (fun y => eventIdLess y x) ++ x :: l.dropWhile (fun y => eventIdLess y x) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons y ys ih =>
      intro hx
      have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
      unfold insertById
      by_cases hl : eventIdLess x y = true
      · rw [ite_eq_left hl]
        have : eventIdLess y x = false := eventIdLess_asymm _ _ hl
        simp [this]
      · rw [ite_eq_right hl]
        have : eventIdLess y x = true := by
          rcases eventIdLess_total x y hxy with h | h
          · exact absurd h hl
          · exact h
        simp only [List.takeWhile_cons, List.dropWhile_cons, this, ite_true, List.cons_append]
        rw [ih (fun h => hx (List.mem_cons_of_mem _ h))]

theorem sortIds_cons (x : EventId) (l : List EventId) : sortIds (x :: l) = insertById x (sortIds l) := rfl

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}
variable (nc : Core)

/-- The new leaf has no children. -/
theorem subT_new (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc) :
    subT (nc :: cs) (some nc.1) = [nc.1] := by
  have h' := treeOK_insert nc h hn
  have hl : leftIds (nc :: cs) (some nc.1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hxm, hrp⟩ := (mem_leftIds h'.cons nc.1 x).mp hx
    obtain ⟨hm, _, _⟩ := h'.rp_ok x hxm nc.1 hrp
    change nc.1 ∈ nc.1 :: cids cs at hm
    rcases List.mem_cons.mp hxm with rfl | hxm'
    · simp only [RPx, ite_true] at hrp
      exact hn.fresh (hn.rp _ hrp).1
    · have hne := ne_of_mem_of_fresh nc hxm' hn.fresh
      simp only [RPx, hne, ite_false] at hrp
      exact hn.fresh (h.rp_ok x hxm' _ hrp).1
  have hr : rightIds (nc :: cs) (some nc.1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hxm, _, hol⟩ := (mem_rightIds h'.cons (some nc.1) x).mp hx
    rcases List.mem_cons.mp hxm with rfl | hxm'
    · simp only [OLx, ite_true] at hol
      exact hn.fresh (hn.ol _ hol)
    · have hne := ne_of_mem_of_fresh nc hxm' hn.fresh
      simp only [OLx, hne, ite_false] at hol
      exact hn.fresh (h.ol_ok x hxm' _ hol).1
  unfold subT
  rw [traverse_succ, hl, hr]
  rfl

/-- Children of `Q` (in `cs`) keep their subtrees. -/
theorem child_unchanged (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc) (c : EventId)
    (hc : c ∈ sortIds (leftIds cs (treeParent nc)) ∨ c ∈ sortIds (rightIds cs (treeParent nc))) :
    subT (nc :: cs) (some c) = subT cs (some c) := by
  obtain ⟨hcm, hlt, hle⟩ := child_rank h _ c hc
  apply subT_unchanged nc h (some c) hle
  · intro he; rw [← he] at hlt; simp at hlt
  · intro x hx he
    rw [← he] at hlt
    rcases sub_rank h _ c x hx with rfl | ⟨_, hr⟩
    · simp at hlt
    · simp only [orank] at hlt; omega

/-- **`S'(Q)` for a left child.** -/
theorem subT_Q_left (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc) (r : EventId)
    (hr : coreRP nc = some r) :
    subT (nc :: cs) (some r) =
      ((sortIds (leftIds cs (some r))).takeWhile (fun y => eventIdLess y nc.1)).flatMap
          (fun c => subT cs (some c)) ++ [nc.1] ++
        ((sortIds (leftIds cs (some r))).dropWhile (fun y => eventIdLess y nc.1)).flatMap
          (fun c => subT cs (some c)) ++ [r] ++
        (sortIds (rightIds cs (some r))).flatMap (fun c => subT cs (some c)) := by
  have h' := treeOK_insert nc h hn
  have hQ : treeParent nc = some r := by simp [treeParent, hr]
  have hrm := (hn.rp r hr).1
  have hpr : orank (rankx rank cs nc) (some r) ≤ (nc :: cs).length := by
    have := h.rank_lt r hrm
    simp only [orank, rankx, ne_of_mem_of_fresh nc hrm hn.fresh, ite_false, List.length_cons]; omega
  rw [S_eq h' (some r) hpr, leftIds_cons, rightIds_cons]
  simp only [hr, ite_true, reduceCtorEq, false_and, ite_false]
  rw [sortIds_cons]
  have hnot : nc.1 ∉ sortIds (leftIds cs (some r)) := by
    rw [mem_sortIds]; intro hm; exact hn.fresh ((mem_leftIds h.cons r _).mp hm).1
  rw [insertById_split _ _ hnot]
  have hu : ∀ c, c ∈ sortIds (leftIds cs (some r)) ∨ c ∈ sortIds (rightIds cs (some r)) →
      subT (nc :: cs) (some c) = subT cs (some c) := by
    intro c hc; rw [← hQ] at hc; exact child_unchanged nc h hn c hc
  rw [List.flatMap_append, List.flatMap_cons, subT_new nc h hn,
    flatMap_congr' _ _ _ (fun c hc => hu c (Or.inl ((List.takeWhile_sublist _).subset hc))),
    flatMap_congr' (List.dropWhile _ _) _ _ (fun c hc => hu c (Or.inl ((List.dropWhile_suffix _).subset hc))),
    flatMap_congr' (sortIds (rightIds cs (some r))) _ _ (fun c hc => hu c (Or.inr hc))]
  simp

/-- **`S'(Q)` for a right child.** -/
theorem subT_Q_right (h : TreeOK cs OL RP rank) (hn : NewLeaf cs OL nc)
    (hr : coreRP nc = none) :
    subT (nc :: cs) (coreOL nc) =
      (sortIds (leftIds cs (coreOL nc))).flatMap (fun c => subT cs (some c)) ++ (coreOL nc).toList ++
        ((sortIds (rightIds cs (coreOL nc))).takeWhile (fun y => eventIdLess y nc.1)).flatMap
          (fun c => subT cs (some c)) ++ [nc.1] ++
        ((sortIds (rightIds cs (coreOL nc))).dropWhile (fun y => eventIdLess y nc.1)).flatMap
          (fun c => subT cs (some c)) := by
  have h' := treeOK_insert nc h hn
  have hQ : treeParent nc = coreOL nc := by simp [treeParent, hr]
  have hpr : orank (rankx rank cs nc) (coreOL nc) ≤ (nc :: cs).length := by
    cases ho : coreOL nc with
    | none => simp [orank]
    | some w =>
        have hwm := hn.ol w ho
        have := h.rank_lt w hwm
        simp only [orank, rankx, ne_of_mem_of_fresh nc hwm hn.fresh, ite_false, List.length_cons]
        omega
  have hleft : leftIds (nc :: cs) (coreOL nc) = leftIds cs (coreOL nc) := by
    rw [leftIds_cons]
    cases coreOL nc with
    | none => rfl
    | some w => simp [hr]
  rw [S_eq h' _ hpr, hleft, rightIds_cons, ite_eq_left ⟨hr, rfl⟩, sortIds_cons]
  have hnot : nc.1 ∉ sortIds (rightIds cs (coreOL nc)) := by
    rw [mem_sortIds]; intro hm; exact hn.fresh ((mem_rightIds h.cons _ _).mp hm).1
  rw [insertById_split _ _ hnot]
  have hu : ∀ c, c ∈ sortIds (leftIds cs (coreOL nc)) ∨ c ∈ sortIds (rightIds cs (coreOL nc)) →
      subT (nc :: cs) (some c) = subT cs (some c) := by
    intro c hc; rw [← hQ] at hc; exact child_unchanged nc h hn c hc
  rw [List.flatMap_append, List.flatMap_cons, subT_new nc h hn,
    flatMap_congr' _ _ _ (fun c hc => hu c (Or.inl hc)),
    flatMap_congr' (List.takeWhile _ _) _ _ (fun c hc => hu c (Or.inr ((List.takeWhile_sublist _).subset hc))),
    flatMap_congr' (List.dropWhile _ _) _ _ (fun c hc => hu c (Or.inr ((List.dropWhile_suffix _).subset hc)))]
  simp

end

end EgWalker
