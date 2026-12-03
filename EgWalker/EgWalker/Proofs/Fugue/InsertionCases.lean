import EgWalker.Proofs.Fugue.InsertionStep

/-!
# B2: the two cases of the insertion step

`InsSetup` collects the hypotheses on a prepared record list `P` and a new
record `n` built by `applyNewInsertion` at gap `gap`.

* `caseA`: `n.rightParent = some p`; `n` becomes a left child of `p`.
* `caseB`: `n.rightParent = none`; `n` becomes a right child of `originLeft n`.

In both cases the scan result equals the position of `n` in the traversal of
the extended tree.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

structure InsSetup (P : MergeItems) (rank : EventId → Nat) (gap : Nat) (n : MergeItem) : Prop where
  tree : TreeOK (P.map itemCore) (OLf P) (RPf P) rank
  nd : (P.map MergeItem.id).Nodup
  trav : P.map MergeItem.id = subT (P.map itemCore) none
  gle : gap ≤ P.length
  hl : n.originLeft = if gap = 0 then none else (P[gap - 1]?).map MergeItem.id
  hr : n.rightParent = insertionRightParent P gap n.originLeft
  fresh : n.id ∉ P.map MergeItem.id
  clos : ∀ x ∈ P, x.prepareCount > 0 → ∀ w, x.originLeft = some w → (itemOf P w).prepareCount > 0

section
variable {P : MergeItems} {rank : EventId → Nat} {gap : Nat} {n : MergeItem}

theorem InsSetup.newLeaf (H : InsSetup P rank gap n) : NewLeaf (P.map itemCore) (OLf P) (itemCore n) where
  fresh := by rw [cids_core]; exact H.fresh
  rp := by
    intro r hr
    have hr' : insertionRightParent P gap n.originLeft = some r := by rw [← H.hr]; exact hr
    obtain ⟨y, hy, hyid, hyol⟩ := insertionRightParent_spec _ _ _ r hr'
    subst hyid
    refine ⟨by rw [cids_core]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    show (itemOf P y.id).originLeft = n.originLeft
    rw [itemOf_mem P H.nd y hy]; exact hyol
  ol := by
    intro w hw
    change n.originLeft = some w at hw
    rw [H.hl] at hw
    split at hw
    · cases hw
    · cases hy : P[gap - 1]? with
      | none => rw [hy] at hw; cases hw
      | some y =>
          rw [hy] at hw; cases hw
          rw [cids_core]; exact List.mem_map.mpr ⟨y, List.mem_of_getElem? hy, rfl⟩

theorem mem_ids_of_subT (H : InsSetup P rank gap n) (x : EventId) (p : Option EventId)
    (X Y : List EventId) (hL : P.map MergeItem.id = X ++ subT (P.map itemCore) p ++ Y)
    (hx : x ∈ subT (P.map itemCore) p) : x ∈ P.map MergeItem.id := by
  rw [hL]; simp [hx]

theorem ne_new (H : InsSetup P rank gap n) (x : EventId) (hx : x ∈ P.map MergeItem.id) : x ≠ n.id :=
  fun h => H.fresh (h ▸ hx)

theorem lt_of_not_lt_ne (a b : EventId) (h : eventIdLess a b = false) (hne : a ≠ b) :
    eventIdLess b a = true := by
  rcases eventIdLess_total a b hne with h' | h'
  · rw [h] at h'; cases h'
  · exact h'

/-- The final list equation, given the decomposition around the insertion point. -/
theorem final_eq (H : InsSetup P rank gap n) (d : Nat) (A B : List EventId)
    (hL : P.map MergeItem.id = A ++ B) (hd : d = A.length) :
    (P.insertIdx d n).map MergeItem.id = A ++ n.id :: B := by
  have hdle : d ≤ P.length := by
    have := congrArg List.length hL; simp at this; omega
  rw [insertIdx_take_drop P d n hdle, List.map_append, List.map_cons, List.map_take, List.map_drop,
    hL, hd, List.take_left, List.drop_left]

end

section
variable {P : MergeItems} {rank : EventId → Nat} {gap : Nat} {n : MergeItem}

theorem itemOf_id (H : InsSetup P rank gap n) (c : EventId) (hc : c ∈ P.map MergeItem.id) :
    (itemOf P c).id = c := by
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hc
  rw [itemOf_mem P H.nd it hit]

theorem subT_items (H : InsSetup P rank gap n) (c : EventId) (hc : c ∈ cids (P.map itemCore)) :
    (subT (P.map itemCore) (some c)).map (itemOf P) =
      ((sortIds (leftIds (P.map itemCore) (some c))).flatMap
        (fun c => subT (P.map itemCore) (some c))).map (itemOf P) ++ itemOf P c ::
      ((sortIds (rightIds (P.map itemCore) (some c))).flatMap
        (fun c => subT (P.map itemCore) (some c))).map (itemOf P) := by
  rw [S_eq H.tree (some c) (orank_le H.tree c hc)]; simp

/-- A whole subtree after the gap, before `right`, invisible, rooted at a child
    with `originLeft = originLeft n`, is a skip block under the stated anchor condition. -/
theorem skip_of_subtree (H : InsSetup P rank gap n) (c : EventId) (hc : c ∈ cids (P.map itemCore))
    (X Y : List EventId) (hXY : P.map MergeItem.id = X ++ subT (P.map itemCore) (some c) ++ Y)
    (hOLc : OLf P c = n.originLeft) (right : Nat) (hleftA : leftAnchorPosition P n.originLeft = gap)
    (hgX : gap ≤ X.length) (hR : X.length + (subT (P.map itemCore) (some c)).length ≤ right)
    (hcnt : ∀ x ∈ subT (P.map itemCore) (some c), (itemOf P x).prepareCount = 0)
    (hcond : right < rightAnchorPosition P (RPf P c) ∨
      (rightAnchorPosition P (RPf P c) = right ∧ eventIdLess c n.id = true)) :
    SkipBlock P n gap right ((subT (P.map itemCore) (some c)).map (itemOf P)) := by
  have hcm : c ∈ P.map MergeItem.id := by rw [← cids_core]; exact hc
  refine ⟨_, _, _, subT_items H c hc,
    block_shape P H.tree H.nd c hc X Y hXY n.originLeft hOLc gap right hleftA hgX hR hcnt, ?_⟩
  rw [itemOf_id H c hcm]; exact hcond

theorem stop_of_subtree (H : InsSetup P rank gap n) (c : EventId) (hc : c ∈ cids (P.map itemCore))
    (X Y : List EventId) (hXY : P.map MergeItem.id = X ++ subT (P.map itemCore) (some c) ++ Y)
    (hOLc : OLf P c = n.originLeft) (right : Nat) (hleftA : leftAnchorPosition P n.originLeft = gap)
    (hgX : gap ≤ X.length) (hR : X.length + (subT (P.map itemCore) (some c)).length ≤ right)
    (hcnt : ∀ x ∈ subT (P.map itemCore) (some c), (itemOf P x).prepareCount = 0)
    (hcond : rightAnchorPosition P (RPf P c) = right ∧ eventIdLess n.id c = true) :
    StopBlock P n gap right ((subT (P.map itemCore) (some c)).map (itemOf P)) := by
  have hcm : c ∈ P.map MergeItem.id := by rw [← cids_core]; exact hc
  refine ⟨_, _, _, subT_items H c hc,
    block_shape P H.tree H.nd c hc X Y hXY n.originLeft hOLc gap right hleftA hgX hR hcnt, ?_⟩
  rw [itemOf_id H c hcm]; exact hcond

end

section
variable {P : MergeItems} {rank : EventId → Nat} {gap : Nat} {n : MergeItem}

/-- **Case A: the new record is a left child of its right parent.** -/
theorem caseA (H : InsSetup P rank gap n) (p : EventId) (hp : n.rightParent = some p) :
    (P.insertIdx (scanInsertionGap P n gap) n).map MergeItem.id =
      subT (itemCore n :: P.map itemCore) none := by
  have htree := H.tree
  obtain ⟨hlo, hleftA, Pre, Post, hLl, hgapEq, -⟩ :=
    left_context P htree H.nd H.trav gap H.gle n.originLeft H.hl
  have hrp : insertionRightParent P gap n.originLeft = some p := by rw [← H.hr]; exact hp
  obtain ⟨pi, as, bs, hdropP, has, hpicnt, hpid, hpiol⟩ := rightParent_found _ _ _ p hrp
  subst hpid
  have hpiP : pi ∈ P := List.mem_of_mem_drop (by rw [hdropP]; simp)
  have hpm : pi.id ∈ cids (P.map itemCore) := by
    rw [cids_core]; exact List.mem_map.mpr ⟨pi, hpiP, rfl⟩
  have hOLp : OLf P pi.id = n.originLeft := by
    show (itemOf P pi.id).originLeft = _; rw [itemOf_mem P H.nd pi hpiP]; exact hpiol
  obtain ⟨y, Zb, Z, hy, hyrp, hyol, hSy, hblk⟩ :=
    spine_lemma htree (rank pi.id + 1) pi.id hpm (by omega)
  rw [hOLp] at hyol
  have hyR : y ∈ sortIds (rightIds (P.map itemCore) n.originLeft) :=
    (mem_sortIds _ _).mpr ((mem_rightIds htree.cons _ y).mpr ⟨hy, hyrp, hyol⟩)
  obtain ⟨R1, R2, hR⟩ := List.append_of_mem hyR
  have hR1_mem : ∀ c ∈ R1, c ∈ sortIds (rightIds (P.map itemCore) n.originLeft) := by
    intro c hc; rw [hR]; simp [hc]
  have hSl := S_eq htree n.originLeft hlo
  have hSp := S_eq htree (some pi.id) (orank_le htree pi.id hpm)
  have hLL : sortIds (leftIds (P.map itemCore) (some pi.id)) =
      (sortIds (leftIds (P.map itemCore) (some pi.id))).takeWhile (fun c => eventIdLess c n.id) ++
      (sortIds (leftIds (P.map itemCore) (some pi.id))).dropWhile (fun c => eventIdLess c n.id) :=
    List.takeWhile_append_dropWhile.symm
  have hPs_mem : ∀ c ∈ (sortIds (leftIds (P.map itemCore) (some pi.id))).takeWhile
      (fun c => eventIdLess c n.id),
      c ∈ sortIds (leftIds (P.map itemCore) (some pi.id)) ∧ eventIdLess c n.id = true :=
    fun c hc => ⟨(List.takeWhile_sublist _).subset hc, takeWhile_mem_true _ _ c hc⟩
  have hPg_mem : ∀ c ∈ (sortIds (leftIds (P.map itemCore) (some pi.id))).dropWhile
      (fun c => eventIdLess c n.id), c ∈ sortIds (leftIds (P.map itemCore) (some pi.id)) :=
    fun c hc => (List.dropWhile_suffix _).subset hc
  have hPg_head : ∀ c t, (sortIds (leftIds (P.map itemCore) (some pi.id))).dropWhile
      (fun c => eventIdLess c n.id) = c :: t → eventIdLess c n.id = false :=
    fun c t h => dropWhile_head_false _ _ c t h
  have hSQ : subT (itemCore n :: P.map itemCore) (some pi.id) =
      ((sortIds (leftIds (P.map itemCore) (some pi.id))).takeWhile
          (fun c => eventIdLess c n.id)).flatMap (fun c => subT (P.map itemCore) (some c)) ++
        [n.id] ++
        ((sortIds (leftIds (P.map itemCore) (some pi.id))).dropWhile
          (fun c => eventIdLess c n.id)).flatMap (fun c => subT (P.map itemCore) (some c)) ++
        [pi.id] ++
        (sortIds (rightIds (P.map itemCore) (some pi.id))).flatMap
          (fun c => subT (P.map itemCore) (some c)) :=
    subT_Q_left (itemCore n) htree H.newLeaf pi.id (by simp [itemCore, coreRP, hp])
  generalize hPsD : (sortIds (leftIds (P.map itemCore) (some pi.id))).takeWhile
    (fun c => eventIdLess c n.id) = Ps at hLL hPs_mem hSQ
  generalize hPgD : (sortIds (leftIds (P.map itemCore) (some pi.id))).dropWhile
    (fun c => eventIdLess c n.id) = Pg at hLL hPg_mem hPg_head hSQ
  rw [hLL, List.flatMap_append] at hSp
  rw [hR, List.flatMap_append, List.flatMap_cons] at hSl
  generalize hFL : (sortIds (leftIds (P.map itemCore) n.originLeft)).flatMap
    (fun c => subT (P.map itemCore) (some c)) = FL at hSl hgapEq
  generalize hFR1 : R1.flatMap (fun c => subT (P.map itemCore) (some c)) = FR1 at hSl
  generalize hFR2 : R2.flatMap (fun c => subT (P.map itemCore) (some c)) = FR2 at hSl
  generalize hFPs : Ps.flatMap (fun c => subT (P.map itemCore) (some c)) = FPs at hSp hSQ
  generalize hFPg : Pg.flatMap (fun c => subT (P.map itemCore) (some c)) = FPg at hSp hSQ
  generalize hFRp : (sortIds (rightIds (P.map itemCore) (some pi.id))).flatMap
    (fun c => subT (P.map itemCore) (some c)) = FRp at hSp hSQ
  have hLfull : P.map MergeItem.id = (Pre ++ FL ++ n.originLeft.toList) ++ FR1 ++ Zb.flatten ++
      FPs ++ FPg ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post) := by
    rw [hLl, hSl, hSy, hSp]; simp
  generalize hU0 : Pre ++ FL ++ n.originLeft.toList = U0 at hLfull hgapEq
  -- the scanned region is prepare-invisible
  have hPsplit : P.map MergeItem.id = (P.take gap).map MergeItem.id ++ as.map MergeItem.id ++
      pi.id :: bs.map MergeItem.id := by
    conv => lhs; rw [← List.take_append_drop gap P]
    rw [hdropP]; simp
  have hA := (uniq_split P H.nd (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg) (FRp ++ Z ++ FR2 ++ Post)
    ((P.take gap).map MergeItem.id ++ as.map MergeItem.id) (bs.map MergeItem.id) pi.id
    (by rw [hLfull] <;> simp) (by rw [hPsplit])).1
  have hlenT : ((P.take gap).map MergeItem.id).length = U0.length := by
    simp only [List.length_map, List.length_take]; have := H.gle; omega
  have hreg : FR1 ++ Zb.flatten ++ FPs ++ FPg = as.map MergeItem.id := by
    have h2 : U0 ++ (FR1 ++ Zb.flatten ++ FPs ++ FPg) =
        (P.take gap).map MergeItem.id ++ as.map MergeItem.id := by
      rw [← hA]; simp
    exact (List.append_inj h2 hlenT.symm).2
  have hcnt0 : ∀ x ∈ FR1 ++ Zb.flatten ++ FPs ++ FPg, (itemOf P x).prepareCount = 0 := by
    intro x hx; rw [hreg] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [itemOf_mem P H.nd a (List.mem_of_mem_drop (by rw [hdropP]; simp [ha]))]
    exact has a ha
  -- the right anchor is the position of `p`
  have hidxp := recordIndexOfId_split P H.nd (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg)
    (FRp ++ Z ++ FR2 ++ Post) pi.id (by rw [hLfull] <;> simp)
  have hright : rightAnchorPosition P n.rightParent =
      (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg).length := by
    rw [hp]; exact rightAnchor_some P _ _ hidxp
  have hkpP : (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg).length < P.length := by
    have := congrArg List.length hLfull; simp at this ⊢; omega
  generalize hkp : (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg).length = kp at hright hkpP hidxp
  -- the skip blocks
  have hbf : (R1.map (fun c => subT (P.map itemCore) (some c)) ++ Zb ++
      Ps.map (fun c => subT (P.map itemCore) (some c))).flatten = FR1 ++ Zb.flatten ++ FPs := by
    simp only [List.flatten_append, ← List.flatMap_def, hFR1, hFPs]
  generalize hblocks : R1.map (fun c => subT (P.map itemCore) (some c)) ++ Zb ++
      Ps.map (fun c => subT (P.map itemCore) (some c)) = blocks at hbf
  have hLb : P.map MergeItem.id = U0 ++ blocks.flatten ++
      (FPg ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post)) := by rw [hbf, hLfull]; simp
  have hdrop : P.drop gap = (blocks.map (List.map (itemOf P))).flatten ++
      (FPg ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post)).map (itemOf P) := by
    rw [← hgapEq, drop_items P H.nd U0
      (blocks.flatten ++ (FPg ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post))) (by rw [hLb]; simp only [List.append_assoc]),
      List.map_append, List.map_flatten]
  have hscan : scanInsertionGap P n gap = gap + blocks.flatten.length := by
    rw [scanInsertionGap_blocks P n gap _ _ hdrop ?skip ?stops, ← List.map_flatten, List.length_map]
    case skip =>
      intro b hb
      obtain ⟨blk, hblkm, rfl⟩ := List.mem_map.mp hb
      rw [hleftA, hright]
      obtain ⟨X, Y, hXY, hX1, hX2⟩ := seg_of_flatten _ U0 _ blocks blk hLb hblkm
      rw [hbf] at hX2
      have hkp' : kp = U0.length + (FR1 ++ Zb.flatten ++ FPs ++ FPg).length := by
        rw [← hkp]; simp
      rw [← hblocks] at hblkm
      simp only [List.mem_append, List.mem_map] at hblkm
      rcases hblkm with (⟨c, hc, rfl⟩ | hz) | ⟨c, hc, rfl⟩
      · obtain ⟨hcm, hcrp, hcol⟩ := child_of_right htree.cons _ c (hR1_mem c hc)
        apply skip_of_subtree H c hcm X Y hXY hcol kp hleftA (by omega)
          (by simp at hX2 hkp' ⊢; omega)
          (fun x hx => hcnt0 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (by rw [← hFR1]; exact List.mem_flatMap.mpr ⟨c, hc, hx⟩)))))
        left; rw [hcrp, rightAnchor_none]; exact hkpP
      · obtain ⟨c, s, rfl, hcm, hcrp, hsZ, hcol⟩ := hblk _ hz
        rw [hOLp] at hcol
        apply skip_of_subtree H c hcm X Y hXY hcol kp hleftA (by omega)
          (by simp at hX2 hkp' ⊢; omega)
          (fun x hx => hcnt0 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatten.mpr ⟨_, hz, hx⟩)))))
        left
        rw [hcrp]
        obtain ⟨k, hk, hk1, _⟩ := idx_in_seg P H.nd
          (U0 ++ FR1 ++ Zb.flatten ++ FPs ++ FPg ++ [pi.id] ++ FRp) Z (FR2 ++ Post)
          (by rw [hLfull] <;> simp) s hsZ
        rw [rightAnchor_some P s k hk]
        simp at hk1 hkp'; omega
      · obtain ⟨hcl, hclt⟩ := hPs_mem c hc
        obtain ⟨hcm, r, hr0, hcrp⟩ := child_of_left htree.cons _ c hcl
        cases hr0
        have hcol : OLf P c = n.originLeft := by
          rw [← hOLp]; exact (htree.rp_ok c hcm pi.id hcrp).2.2.symm
        apply skip_of_subtree H c hcm X Y hXY hcol kp hleftA (by omega)
          (by simp at hX2 hkp' ⊢; omega)
          (fun x hx => hcnt0 x (List.mem_append_left _ (List.mem_append_right _
            (by rw [← hFPs]; exact List.mem_flatMap.mpr ⟨c, hc, hx⟩))))
        right; exact ⟨by rw [hcrp, rightAnchor_some P _ _ hidxp], hclt⟩
    case stops =>
      rw [hleftA, hright]
      cases hPgc : Pg with
      | nil =>
          have hF0 : FPg = [] := by rw [← hFPg, hPgc]; rfl
          rw [hF0]
          right; left
          refine ⟨itemOf P pi.id, (FRp ++ Z ++ FR2 ++ Post).map (itemOf P), by simp, Or.inl ?_⟩
          rw [itemOf_mem P H.nd pi hpiP]; omega
      | cons c Pg' =>
          have hF1 : FPg = subT (P.map itemCore) (some c) ++
              Pg'.flatMap (fun c => subT (P.map itemCore) (some c)) := by rw [← hFPg, hPgc]; simp
          rw [hF1]
          right; right
          refine ⟨(subT (P.map itemCore) (some c)).map (itemOf P),
            (Pg'.flatMap (fun c => subT (P.map itemCore) (some c)) ++
              pi.id :: (FRp ++ Z ++ FR2 ++ Post)).map (itemOf P), by simp, ?_⟩
          have hcl := hPg_mem c (by rw [hPgc]; simp)
          obtain ⟨hcm, r, hr0, hcrp⟩ := child_of_left htree.cons _ c hcl
          cases hr0
          have hcol : OLf P c = n.originLeft := by
            rw [← hOLp]; exact (htree.rp_ok c hcm pi.id hcrp).2.2.symm
          have hhead := hPg_head c Pg' hPgc
          have hne : c ≠ n.id := ne_new H c (by rw [← cids_core]; exact hcm)
          apply stop_of_subtree H c hcm (U0 ++ blocks.flatten)
            (Pg'.flatMap (fun c => subT (P.map itemCore) (some c)) ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post))
            (by rw [hLb, hF1]; simp) hcol kp hleftA (by simp; omega)
            (by have := hkp; rw [hF1] at this; rw [hbf]; simp at this ⊢; omega)
            (fun x hx => hcnt0 x (List.mem_append_right _ (by rw [hF1]; exact List.mem_append_left _ hx)))
          exact ⟨by rw [hcrp, rightAnchor_some P _ _ hidxp], lt_of_not_lt_ne _ _ hhead hne⟩
  -- the traversal of the extended tree
  have hQ : treeParent (itemCore n) = some pi.id := by simp [treeParent, itemCore, coreRP, hp]
  obtain ⟨X', Y', hX1, hX2⟩ := replacement (itemCore n) htree H.newLeaf
    ((P.map itemCore).length + 2) none (by simp [orank]) (by simp [orank])
    (Or.inr ⟨pi.id, hQ, by rw [← H.trav]; exact List.mem_map.mpr ⟨pi, hpiP, rfl⟩⟩)
    (by rw [← H.trav]; exact H.nd)
  rw [hQ] at hX1 hX2
  have hm : (subT (P.map itemCore) (some pi.id)).head? = (FPs ++ FPg ++ [pi.id] ++ FRp).head? := by
    rw [hSp]; simp
  have hne : FPs ++ FPg ++ [pi.id] ++ FRp ≠ [] := by simp
  obtain ⟨m, hm'⟩ : ∃ m, (subT (P.map itemCore) (some pi.id)).head? = some m := by
    rw [hm]
    cases h : FPs ++ FPg ++ [pi.id] ++ FRp with
    | nil => exact absurd h hne
    | cons a t => exact ⟨a, rfl⟩
  have hu := uniq_seg P H.nd X' _ Y' (U0 ++ FR1 ++ Zb.flatten) (Z ++ FR2 ++ Post) m hm'
    (by rw [H.trav]; exact hX1) (by rw [hLfull, hSp]; simp)
  obtain ⟨rfl, rfl⟩ := hu
  rw [hX2, hSQ, hscan]
  rw [final_eq H _ (U0 ++ FR1 ++ Zb.flatten ++ FPs) (FPg ++ pi.id :: (FRp ++ Z ++ FR2 ++ Post))
    (by rw [hLfull] <;> simp) (by rw [hbf]; simp; omega)]
  simp

end

section
variable {P : MergeItems} {rank : EventId → Nat} {gap : Nat} {n : MergeItem}

/-- **Case B: the new record is a right child of its left origin.** -/
theorem caseB (H : InsSetup P rank gap n) (hp : n.rightParent = none) :
    (P.insertIdx (scanInsertionGap P n gap) n).map MergeItem.id =
      subT (itemCore n :: P.map itemCore) none := by
  have htree := H.tree
  obtain ⟨hlo, hleftA, Pre, Post, hLl, hgapEq, hSucc⟩ :=
    left_context P htree H.nd H.trav gap H.gle n.originLeft H.hl
  have hSl := S_eq htree n.originLeft hlo
  have hRR : sortIds (rightIds (P.map itemCore) n.originLeft) =
      (sortIds (rightIds (P.map itemCore) n.originLeft)).takeWhile (fun c => eventIdLess c n.id) ++
      (sortIds (rightIds (P.map itemCore) n.originLeft)).dropWhile (fun c => eventIdLess c n.id) :=
    List.takeWhile_append_dropWhile.symm
  have hRs_mem : ∀ c ∈ (sortIds (rightIds (P.map itemCore) n.originLeft)).takeWhile
      (fun c => eventIdLess c n.id),
      c ∈ sortIds (rightIds (P.map itemCore) n.originLeft) ∧ eventIdLess c n.id = true :=
    fun c hc => ⟨(List.takeWhile_sublist _).subset hc, takeWhile_mem_true _ _ c hc⟩
  have hRg_mem : ∀ c ∈ (sortIds (rightIds (P.map itemCore) n.originLeft)).dropWhile
      (fun c => eventIdLess c n.id), c ∈ sortIds (rightIds (P.map itemCore) n.originLeft) :=
    fun c hc => (List.dropWhile_suffix _).subset hc
  have hRg_head : ∀ c t, (sortIds (rightIds (P.map itemCore) n.originLeft)).dropWhile
      (fun c => eventIdLess c n.id) = c :: t → eventIdLess c n.id = false :=
    fun c t h => dropWhile_head_false _ _ c t h
  have hSQ : subT (itemCore n :: P.map itemCore) n.originLeft =
      (sortIds (leftIds (P.map itemCore) n.originLeft)).flatMap
          (fun c => subT (P.map itemCore) (some c)) ++ n.originLeft.toList ++
        ((sortIds (rightIds (P.map itemCore) n.originLeft)).takeWhile
          (fun c => eventIdLess c n.id)).flatMap (fun c => subT (P.map itemCore) (some c)) ++
        [n.id] ++
        ((sortIds (rightIds (P.map itemCore) n.originLeft)).dropWhile
          (fun c => eventIdLess c n.id)).flatMap (fun c => subT (P.map itemCore) (some c)) :=
    subT_Q_right (itemCore n) htree H.newLeaf (by simp [itemCore, coreRP, hp])
  have hRall : ∀ c ∈ sortIds (rightIds (P.map itemCore) n.originLeft),
      c ∈ cids (P.map itemCore) ∧ RPf P c = none ∧ OLf P c = n.originLeft :=
    fun c hc => child_of_right htree.cons _ c hc
  generalize hRsD : (sortIds (rightIds (P.map itemCore) n.originLeft)).takeWhile
    (fun c => eventIdLess c n.id) = Rs at hRR hRs_mem hSQ
  generalize hRgD : (sortIds (rightIds (P.map itemCore) n.originLeft)).dropWhile
    (fun c => eventIdLess c n.id) = Rg at hRR hRg_mem hRg_head hSQ
  rw [hRR, List.flatMap_append] at hSl
  generalize hFL : (sortIds (leftIds (P.map itemCore) n.originLeft)).flatMap
    (fun c => subT (P.map itemCore) (some c)) = FL at hSl hgapEq hSQ
  generalize hFRs : Rs.flatMap (fun c => subT (P.map itemCore) (some c)) = FRs at hSl hSQ
  generalize hFRg : Rg.flatMap (fun c => subT (P.map itemCore) (some c)) = FRg at hSl hSQ
  have hLfull : P.map MergeItem.id = (Pre ++ FL ++ n.originLeft.toList) ++ FRs ++ FRg ++ Post := by
    rw [hLl, hSl]; simp
  generalize hU0 : Pre ++ FL ++ n.originLeft.toList = U0 at hLfull hgapEq
  have hmemR : ∀ x ∈ FRs ++ FRg, ∃ c ∈ sortIds (rightIds (P.map itemCore) n.originLeft),
      x ∈ subT (P.map itemCore) (some c) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [← hFRs] at hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      exact ⟨c, (hRs_mem c hc).1, hxc⟩
    · rw [← hFRg] at hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      exact ⟨c, hRg_mem c hc, hxc⟩
  -- ids after the gap
  have hDid : (P.drop gap).map MergeItem.id = FRs ++ FRg ++ Post := by
    rw [List.map_drop, hLfull, ← hgapEq]; simp
  have hDnd : (FRs ++ FRg ++ Post).Nodup := by
    rw [← hDid, List.map_drop]; exact H.nd.sublist (List.drop_sublist _ _)
  -- the scanned region is prepare-invisible
  have hcnt0 : ∀ x ∈ FRs ++ FRg, (itemOf P x).prepareCount = 0 := by
    intro x hx
    apply Classical.byContradiction
    intro hpos
    have hxP : itemOf P x ∈ P.drop gap := by
      have hx' : x ∈ (P.drop gap).map MergeItem.id := by rw [hDid]; exact List.mem_append_left _ hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx'
      rw [itemOf_mem P H.nd it (List.mem_of_mem_drop hit)]; exact hit
    have hrp : insertionRightParent P gap n.originLeft = none := by rw [← H.hr]; exact hp
    rcases rightParent_none P gap n.originLeft hrp with hall | ⟨y, as, bs, hdropP, has, hycnt, hyol⟩
    · exact hpos (hall _ hxP)
    · have hyP : y ∈ P := List.mem_of_mem_drop (by rw [hdropP]; simp)
      have hE : FRs ++ FRg ++ Post = as.map MergeItem.id ++ y.id :: bs.map MergeItem.id := by
        rw [← hDid, hdropP]; simp
      have hnotas : ∀ z, z ∈ as.map MergeItem.id → (itemOf P z).prepareCount = 0 := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        rw [itemOf_mem P H.nd a (List.mem_of_mem_drop (by rw [hdropP]; simp [ha]))]
        exact has a ha
      -- the first present record lies in the scanned region
      have hyR : y.id ∈ FRs ++ FRg := by
        rcases List.append_eq_append_iff.mp hE with ⟨as', h1, _⟩ | ⟨bs', h1, h2⟩
        · exact absurd (hnotas x (by rw [h1]; exact List.mem_append_left _ hx)) hpos
        · cases bs' with
          | nil => simp at h1; exact absurd (hnotas x (by rw [← h1]; exact hx)) hpos
          | cons b t =>
              simp only [List.cons_append, List.cons.injEq] at h2
              rw [h1, h2.1]; simp
      obtain ⟨c, hcR, hyc⟩ := hmemR _ hyR
      obtain ⟨_, _, hcol⟩ := hRall c hcR
      rcases ol_in_subtree htree _ (some c) y.id hyc with h1 | ⟨w, hw, hb⟩
      · simp only [baseOL] at h1
        apply hyol
        have : OLf P y.id = y.originLeft := by
          show (itemOf P y.id).originLeft = _; rw [itemOf_mem P H.nd y hyP]
        rw [← this, h1, hcol]
      · have hyw : y.originLeft = some w := by
          have : OLf P y.id = y.originLeft := by
            show (itemOf P y.id).originLeft = _; rw [itemOf_mem P H.nd y hyP]
          rw [← this]; exact hw
        have hwpos := H.clos y hyP hycnt w hyw
        -- `w` precedes `y` after the gap
        have hinf : subT (P.map itemCore) (some c) <:+: FRs ++ FRg ++ Post := by
          have : subT (P.map itemCore) (some c) <:+: FRs ++ FRg := by
            rcases List.mem_append.mp (show c ∈ Rs ++ Rg by rw [← hRR]; exact hcR) with hc | hc
            · rw [← hFRs]
              obtain ⟨s', t', hst⟩ := infix_flatMap (fun c => subT (P.map itemCore) (some c)) Rs c hc
              exact ⟨s', t' ++ FRg, by rw [← hst]; simp⟩
            · rw [← hFRg]
              obtain ⟨s', t', hst⟩ := infix_flatMap (fun c => subT (P.map itemCore) (some c)) Rg c hc
              exact ⟨FRs ++ s', t', by rw [← hst]; simp⟩
          obtain ⟨s', t', hst⟩ := this
          exact ⟨s', t' ++ Post, by rw [← hst]; simp⟩
        obtain ⟨E1, E2, hE12, hwE, hyE⟩ := before_infix hb hinf
        have hwas : w ∈ as.map MergeItem.id := by
          rw [hE12] at hE
          rcases List.append_eq_append_iff.mp hE with ⟨t, h1, _⟩ | ⟨t, h1, h2⟩
          · rw [h1]; exact List.mem_append_left _ hwE
          · cases t with
            | nil => simp at h1; rw [← h1]; exact hwE
            | cons a t' =>
                exfalso
                simp only [List.cons_append, List.cons.injEq] at h2
                rw [hE12] at hDnd
                have hyE1 : y.id ∈ E1 := by rw [h1, h2.1]; simp
                exact (List.nodup_append.mp hDnd).2.2 _ hyE1 _ hyE rfl
        have := hnotas w hwas
        omega
  -- blocks
  have hbf : (Rs.map (fun c => subT (P.map itemCore) (some c))).flatten = FRs := by
    rw [← List.flatMap_def, hFRs]
  generalize hblocks : Rs.map (fun c => subT (P.map itemCore) (some c)) = blocks at hbf
  have hLb : P.map MergeItem.id = U0 ++ blocks.flatten ++ (FRg ++ Post) := by
    rw [hbf, hLfull]; simp
  have hdrop : P.drop gap = (blocks.map (List.map (itemOf P))).flatten ++
      (FRg ++ Post).map (itemOf P) := by
    rw [← hgapEq, drop_items P H.nd U0 (blocks.flatten ++ (FRg ++ Post))
      (by rw [hLb]; simp only [List.append_assoc]), List.map_append, List.map_flatten]
  have hright : rightAnchorPosition P n.rightParent = P.length := by rw [hp]; rfl
  have hscan : scanInsertionGap P n gap = gap + blocks.flatten.length := by
    rw [scanInsertionGap_blocks P n gap _ _ hdrop ?skip ?stops, ← List.map_flatten, List.length_map]
    case skip =>
      intro b hb
      obtain ⟨blk, hblkm, rfl⟩ := List.mem_map.mp hb
      rw [hleftA, hright]
      obtain ⟨X, Y, hXY, hX1, hX2⟩ := seg_of_flatten _ U0 _ blocks blk hLb hblkm
      rw [← hblocks] at hblkm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hblkm
      obtain ⟨hcR, hclt⟩ := hRs_mem c hc
      obtain ⟨hcm, hcrp, hcol⟩ := hRall c hcR
      have hlen := congrArg List.length hXY
      simp only [List.length_append, List.length_map] at hlen
      apply skip_of_subtree H c hcm X Y hXY hcol P.length hleftA (by omega) (by omega)
        (fun x hx => hcnt0 x (List.mem_append_left _
          (by rw [← hFRs]; exact List.mem_flatMap.mpr ⟨c, hc, hx⟩)))
      right; exact ⟨by rw [hcrp]; rfl, hclt⟩
    case stops =>
      rw [hleftA, hright]
      cases hRgc : Rg with
      | nil =>
          have hF0 : FRg = [] := by rw [← hFRg, hRgc]; rfl
          rw [hF0, List.nil_append]
          cases hPost : Post with
          | nil => left; rfl
          | cons z t =>
              right; left
              refine ⟨itemOf P z, t.map (itemOf P), rfl, Or.inr ?_⟩
              have := hSucc z (by rw [hPost]; rfl)
              rw [hleftA] at this; exact this
      | cons c Rg' =>
          have hF1 : FRg = subT (P.map itemCore) (some c) ++
              Rg'.flatMap (fun c => subT (P.map itemCore) (some c)) := by rw [← hFRg, hRgc]; simp
          rw [hF1]
          right; right
          refine ⟨(subT (P.map itemCore) (some c)).map (itemOf P),
            (Rg'.flatMap (fun c => subT (P.map itemCore) (some c)) ++ Post).map (itemOf P),
            by simp, ?_⟩
          have hcR := hRg_mem c (by rw [hRgc]; simp)
          obtain ⟨hcm, hcrp, hcol⟩ := hRall c hcR
          have hhead := hRg_head c Rg' hRgc
          have hne : c ≠ n.id := ne_new H c (by rw [← cids_core]; exact hcm)
          have hXY : P.map MergeItem.id = (U0 ++ blocks.flatten) ++ subT (P.map itemCore) (some c) ++
              (Rg'.flatMap (fun c => subT (P.map itemCore) (some c)) ++ Post) := by
            rw [hLb, hF1]; simp
          have hlen := congrArg List.length hXY
          simp only [List.length_append, List.length_map] at hlen
          apply stop_of_subtree H c hcm (U0 ++ blocks.flatten) _ hXY hcol P.length hleftA
            (by simp; omega) (by simp only [List.length_append]; omega)
            (fun x hx => hcnt0 x (List.mem_append_right _
              (by rw [hF1]; exact List.mem_append_left _ hx)))
          exact ⟨by rw [hcrp]; rfl, lt_of_not_lt_ne _ _ hhead hne⟩
  -- the traversal of the extended tree
  have hQ : treeParent (itemCore n) = n.originLeft := by simp [treeParent, itemCore, coreRP, coreOL, hp]
  have hQcond : (none : Option EventId) = treeParent (itemCore n) ∨
      ∃ qq, treeParent (itemCore n) = some qq ∧ qq ∈ subT (P.map itemCore) none := by
    rw [hQ]
    cases hl : n.originLeft with
    | none => left; rfl
    | some w =>
        right
        refine ⟨w, rfl, ?_⟩
        rw [← H.trav, hLl, hl]
        have : w ∈ subT (P.map itemCore) (some w) := by unfold subT; exact self_mem_traverse _ w
        simp [this]
  obtain ⟨X', Y', hX1, hX2⟩ := replacement (itemCore n) htree H.newLeaf
    ((P.map itemCore).length + 2) none (by simp [orank]) (by simp [orank]) hQcond
    (by rw [← H.trav]; exact H.nd)
  rw [hQ] at hX1 hX2
  have hXY' : X' = Pre ∧ Y' = Post := by
    cases hS : subT (P.map itemCore) n.originLeft with
    | cons m t =>
        have := uniq_seg P H.nd X' (subT (P.map itemCore) n.originLeft) Y' Pre Post m
          (by rw [hS]; rfl) (by rw [H.trav]; exact hX1) hLl
        exact this
    | nil =>
        have hl0 : n.originLeft = none := by
          cases hl : n.originLeft with
          | none => rfl
          | some w =>
              have : w ∈ subT (P.map itemCore) (some w) := by unfold subT; exact self_mem_traverse _ w
              rw [hl] at hS; rw [hS] at this; simp at this
        have hS0 : subT (P.map itemCore) none = [] := by rw [← hl0]; exact hS
        have hP0 : P.map MergeItem.id = [] := by rw [H.trav, hS0]
        rw [hS, hP0] at hLl
        rw [hS0] at hX1
        simp at hLl hX1
        exact ⟨hX1.1.trans hLl.1.symm, hX1.2.2.trans hLl.2.symm⟩
  obtain ⟨hX', hY'⟩ := hXY'
  rw [hX', hY'] at hX2
  rw [hX2, hSQ, hscan]
  rw [final_eq H _ (U0 ++ FRs) (FRg ++ Post)
    (by rw [hLfull] <;> simp) (by rw [hbf]; simp; omega)]
  rw [← hU0]; simp

end

end EgWalker
