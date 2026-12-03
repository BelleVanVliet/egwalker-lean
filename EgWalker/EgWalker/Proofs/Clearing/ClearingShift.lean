import EgWalker.Proofs.Clearing.ClearingScan

/-!
# Full clearing: far right parents under list changes

`farRP` and `BeforeOld` (`ClearingScan.lean`) read only record IDs, origins
and positions. This module shows:

* they depend only on `L.map idOl` (so prepare steps and deletions, which
  change counts and effect flags only, preserve them);
* inserting a fresh, non-old record leaves `nextOld` and `farRP` unchanged and
  preserves `BeforeOld`.

`BeforeOld` is restated here in the form used from now on (`BeforeNext`):
`q` lies before the next old record after the origin.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def idOl (x : MergeItem) : EventId × Option EventId := (x.id, x.originLeft)

/-! ## Dependence on IDs and origins only -/

theorem recordIndexOfId_congr (L1 L2 : MergeItems) (h : L1.map MergeItem.id = L2.map MergeItem.id)
    (w : EventId) : recordIndexOfId L1 w = recordIndexOfId L2 w := by
  have hlen : L1.length = L2.length := by
    have := congrArg List.length h; simpa using this
  unfold recordIndexOfId
  rw [hlen]
  congr 1
  funext i
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map] at this
  cases h1 : L1[i]? <;> cases h2 : L2[i]? <;> rw [h1, h2] at this <;> simp at this
  all_goals first | rfl | simp [this]

theorem ids_of_idOl {L1 L2 : MergeItems} (h : L1.map idOl = L2.map idOl) :
    L1.map MergeItem.id = L2.map MergeItem.id := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def, idOl] using this

theorem leftAnchor_congr (L1 L2 : MergeItems) (h : L1.map MergeItem.id = L2.map MergeItem.id)
    (w : Option EventId) : leftAnchorPosition L1 w = leftAnchorPosition L2 w := by
  have hlen : L1.length = L2.length := by
    have := congrArg List.length h; simpa using this
  cases w <;> simp [leftAnchorPosition, recordIndexOfId_congr L1 L2 h, hlen]

theorem rightAnchor_congr (L1 L2 : MergeItems) (h : L1.map MergeItem.id = L2.map MergeItem.id)
    (w : Option EventId) : rightAnchorPosition L1 w = rightAnchorPosition L2 w := by
  have hlen : L1.length = L2.length := by
    have := congrArg List.length h; simpa using this
  cases w <;> simp [rightAnchorPosition, recordIndexOfId_congr L1 L2 h, hlen]

theorem nextOld_congr (O : List EventId) (L1 L2 : MergeItems) (h : L1.map idOl = L2.map idOl)
    (l : Option EventId) : (nextOld O L1 l).map idOl = (nextOld O L2 l).map idOl := by
  unfold nextOld
  rw [leftAnchor_congr L1 L2 (ids_of_idOl h)]
  generalize leftAnchorPosition L2 l = a
  have hd : (L1.drop a).map idOl = (L2.drop a).map idOl := by rw [List.map_drop, List.map_drop, h]
  have e : ∀ L : MergeItems, ((L.drop a).find? (fun x => O.contains x.id)).map idOl =
      ((L.drop a).map idOl).find? (fun p => O.contains p.1) := by
    intro L; rw [List.find?_map]; rfl
  rw [e, e, hd]

theorem farRP_congr (O : List EventId) (L1 L2 : MergeItems) (h : L1.map idOl = L2.map idOl)
    (l : Option EventId) : farRP O L1 l = farRP O L2 l := by
  have := nextOld_congr O L1 L2 h l
  unfold farRP
  cases h1 : nextOld O L1 l <;> cases h2 : nextOld O L2 l <;> rw [h1, h2] at this <;>
    simp [idOl] at this
  all_goals first | rfl | simp [this.1, this.2]

/-! ## The relative position of `q` and the next old record -/


theorem beforeNext_congr (O : List EventId) (L1 L2 : MergeItems) (h : L1.map idOl = L2.map idOl)
    (l : Option EventId) (q : EventId) (hb : BeforeNext O L1 l q) : BeforeNext O L2 l q := by
  intro d hd
  have := nextOld_congr O L1 L2 h l
  rw [hd] at this
  cases h1 : nextOld O L1 l with
  | none => rw [h1] at this; cases this
  | some d1 =>
      rw [h1] at this
      simp only [Option.map_some, Option.some.injEq, idOl, Prod.mk.injEq] at this
      have hlt := hb d1 h1
      rw [rightAnchor_congr L1 L2 (ids_of_idOl h), rightAnchor_congr L1 L2 (ids_of_idOl h),
        this.1] at hlt
      exact hlt

/-! ## Inserting a fresh record -/

/-- Index shift caused by inserting at `d`. -/
def sh (d k : Nat) : Nat := if k < d then k else k + 1

theorem sh_lt_iff (d a b : Nat) : sh d a < sh d b ↔ a < b := by
  unfold sh; split <;> split <;> omega

theorem getElem?_insertIdx_sh (L : MergeItems) (d k : Nat) (m : MergeItem) :
    (L.insertIdx d m)[sh d k]? = L[k]? := by
  rw [List.getElem?_insertIdx]
  unfold sh
  by_cases hk : k < d
  · simp [hk]
  · simp only [hk, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

theorem ids_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length) :
    (L.insertIdx d m).map MergeItem.id = (L.map MergeItem.id).insertIdx d m.id :=
  map_insertIdx' _ _ _ _ hd

theorem nodup_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id) :
    ((L.insertIdx d m).map MergeItem.id).Nodup := by
  rw [ids_insertIdx L d m hd, insertIdx_take_drop _ d _ (by simpa using hd)]
  have hp : ((L.map MergeItem.id).take d ++ m.id :: (L.map MergeItem.id).drop d).Perm
      (m.id :: ((L.map MergeItem.id).take d ++ (L.map MergeItem.id).drop d)) := List.perm_middle
  rw [hp.nodup_iff, List.take_append_drop]
  exact List.nodup_cons.mpr ⟨hm, hnd⟩

theorem mem_ids_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (w : EventId) : w ∈ (L.insertIdx d m).map MergeItem.id ↔ w = m.id ∨ w ∈ L.map MergeItem.id := by
  rw [ids_insertIdx L d m hd, List.mem_insertIdx (by simpa using hd)]

theorem recordIndexOfId_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id) (w : EventId)
    (hw : w ≠ m.id) :
    recordIndexOfId (L.insertIdx d m) w = (recordIndexOfId L w).map (sh d) := by
  have hnd' := nodup_insertIdx L d m hd hnd hm
  by_cases hmem : w ∈ L.map MergeItem.id
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hxk : L[k]? = some x := by rw [List.getElem?_eq_getElem hk, hkx]
    rw [recordIndexOfId_getElem L hnd k x hxk,
      recordIndexOfId_getElem _ hnd' (sh d k) x (by rw [getElem?_insertIdx_sh]; exact hxk)]
    rfl
  · rw [recordIndexOfId_none L w hmem, recordIndexOfId_none]
    · rfl
    · rw [mem_ids_insertIdx L d m hd]; rintro (h | h)
      · exact hw h
      · exact hmem h

theorem rightAnchor_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id) (w : EventId)
    (hw : w ∈ L.map MergeItem.id) :
    rightAnchorPosition (L.insertIdx d m) (some w) = sh d (rightAnchorPosition L (some w)) := by
  have hwm : w ≠ m.id := fun h => hm (h ▸ hw)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hxk : L[k]? = some x := by rw [List.getElem?_eq_getElem hk, hkx]
  simp only [rightAnchorPosition]
  rw [recordIndexOfId_insertIdx L d m hd hnd hm _ hwm, recordIndexOfId_getElem L hnd k x hxk]
  rfl

theorem drop_anchor_insertIdx (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id) (l : Option EventId)
    (hl : ∀ w, l = some w → w ≠ m.id) :
    (L.insertIdx d m).drop (leftAnchorPosition (L.insertIdx d m) l) =
        L.drop (leftAnchorPosition L l) ∨
      ∃ A B, L.drop (leftAnchorPosition L l) = A ++ B ∧
        (L.insertIdx d m).drop (leftAnchorPosition (L.insertIdx d m) l) = A ++ m :: B := by
  have hins := insertIdx_take_drop L d m hd
  have htl : (L.take d).length = d := by simp; omega
  cases l with
  | none =>
      right
      refine ⟨L.take d, L.drop d, by simp [leftAnchorPosition], ?_⟩
      simp only [leftAnchorPosition, List.drop_zero]; exact hins
  | some w =>
      have hwm := hl w rfl
      simp only [leftAnchorPosition]
      rw [recordIndexOfId_insertIdx L d m hd hnd hm w hwm]
      cases hk : recordIndexOfId L w with
      | none =>
          left
          have hlen : (L.insertIdx d m).length = L.length + 1 := by
            rw [List.length_insertIdx, ite_eq_left hd]
          simp only [Option.map_none, Option.getD_none, hlen]
          rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      | some k =>
          simp only [Option.map_some, Option.getD_some]
          unfold sh
          by_cases hkd : k < d
          · right
            rw [ite_eq_left hkd, hins]
            refine ⟨(L.take d).drop (k + 1), L.drop d, ?_, ?_⟩
            · conv => lhs; rw [← List.take_append_drop d L]
              rw [List.drop_append_of_le_length (by omega)]
            · rw [List.drop_append_of_le_length (by omega)]
          · left
            rw [ite_eq_right hkd, hins, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              htl, show k + 1 + 1 - d = (k + 1 - d) + 1 by omega, List.drop_succ_cons, List.drop_drop,
              show d + (k + 1 - d) = k + 1 by omega]

theorem nextOld_insertIdx (O : List EventId) (L : MergeItems) (d : Nat) (m : MergeItem)
    (hd : d ≤ L.length) (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id)
    (hmO : m.id ∉ O) (l : Option EventId) (hl : ∀ w, l = some w → w ≠ m.id) :
    nextOld O (L.insertIdx d m) l = nextOld O L l := by
  unfold nextOld
  rcases drop_anchor_insertIdx L d m hd hnd hm l hl with h | ⟨A, B, h1, h2⟩
  · rw [h]
  · rw [h1, h2, find?_skip]
    cases h : O.contains m.id
    · rfl
    · exact absurd (mem_of_contains h) hmO

theorem farRP_insertIdx (O : List EventId) (L : MergeItems) (d : Nat) (m : MergeItem)
    (hd : d ≤ L.length) (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id)
    (hmO : m.id ∉ O) (l : Option EventId) (hl : ∀ w, l = some w → w ≠ m.id) :
    farRP O (L.insertIdx d m) l = farRP O L l := by
  unfold farRP; rw [nextOld_insertIdx O L d m hd hnd hm hmO l hl]

theorem nextOld_mem (O : List EventId) (L : MergeItems) (l : Option EventId) (z : MergeItem)
    (h : nextOld O L l = some z) : z ∈ L ∧ z.id ∈ O := by
  unfold nextOld at h
  have hp := @List.find?_some _ (fun x : MergeItem => O.contains x.id) _ _ h
  exact ⟨List.mem_of_mem_drop (List.mem_of_find?_eq_some h), mem_of_contains hp⟩

theorem beforeNext_insertIdx (O : List EventId) (L : MergeItems) (d : Nat) (m : MergeItem)
    (hd : d ≤ L.length) (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id)
    (hmO : m.id ∉ O) (l : Option EventId) (hl : ∀ w, l = some w → w ≠ m.id) (q : EventId)
    (hq : q ∈ L.map MergeItem.id) (hb : BeforeNext O L l q) :
    BeforeNext O (L.insertIdx d m) l q := by
  intro z hz
  rw [nextOld_insertIdx O L d m hd hnd hm hmO l hl] at hz
  have hzL := (nextOld_mem O L l z hz).1
  have hzid : z.id ∈ L.map MergeItem.id := List.mem_map_of_mem hzL
  rw [rightAnchor_insertIdx L d m hd hnd hm q hq, rightAnchor_insertIdx L d m hd hnd hm z.id hzid,
    sh_lt_iff]
  exact hb z hz

/-! ## Generic list facts -/

theorem getElem?_insertIdx_cases {α} (L : List α) (d j : Nat) (m x : α)
    (h : (L.insertIdx d m)[j]? = some x) :
    (j = d ∧ x = m) ∨ ∃ k, j = sh d k ∧ L[k]? = some x := by
  rw [List.getElem?_insertIdx] at h
  by_cases h1 : j < d
  · rw [ite_eq_left h1] at h; exact Or.inr ⟨j, by simp [sh, h1], h⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : j = d
    · rw [ite_eq_left h2] at h
      split at h
      · cases h; exact Or.inl ⟨h2, rfl⟩
      · cases h
    · rw [ite_eq_right h2] at h
      exact Or.inr ⟨j - 1, by unfold sh; rw [ite_eq_right (by omega)]; omega, h⟩

/-- Consecutive kept records shift `sig` by one each. -/
theorem sig_add_kept (R : List EventId) (L : MergeItems) (g : Nat) :
    ∀ m, (∀ i, i < m → ∀ z, L[g + i]? = some z → z.id ∉ R) → g + m ≤ L.length →
      sig R L (g + m) = sig R L g + m := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
      intro h hl
      have hlt : g + m < L.length := by omega
      have := sig_succ_keep R L (g + m) L[g + m] (List.getElem?_eq_getElem hlt)
        (h m (by omega) _ (List.getElem?_eq_getElem hlt))
      rw [← Nat.add_assoc, this, ih (fun i hi z hz => h i (by omega) z hz) (by omega)]; omega

/-- Origins that are records (or none) are determined by their left anchor. -/
theorem leftAnchor_inj (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup) (w1 w2 : Option EventId)
    (h1 : ∀ u, w1 = some u → u ∈ L.map MergeItem.id) (h2 : ∀ u, w2 = some u → u ∈ L.map MergeItem.id)
    (h : leftAnchorPosition L w1 = leftAnchorPosition L w2) : w1 = w2 := by
  cases w1 with
  | none => cases w2 with
    | none => rfl
    | some u => simp [leftAnchorPosition] at h
  | some u1 => cases w2 with
    | none => simp [leftAnchorPosition] at h
    | some u2 =>
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp (h1 _ rfl)
        obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp (h2 _ rfl)
        obtain ⟨k1, hk1, e1⟩ := List.getElem_of_mem hx1
        obtain ⟨k2, hk2, e2⟩ := List.getElem_of_mem hx2
        have g1 : L[k1]? = some x1 := by rw [List.getElem?_eq_getElem hk1, e1]
        have g2 : L[k2]? = some x2 := by rw [List.getElem?_eq_getElem hk2, e2]
        simp only [leftAnchorPosition, recordIndexOfId_getElem L hnd k1 x1 g1,
          recordIndexOfId_getElem L hnd k2 x2 g2, Option.getD_some, Nat.add_right_cancel_iff] at h
        subst h
        rw [g1] at g2; cases g2; rfl

/-- A record of the cleared list comes from a kept record of the basic list. -/
theorem rel_getElem (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (k : Nat) (z : MergeItem) (hz : L'[k]? = some z) :
    ∃ z0, (dropIds R L)[k]? = some z0 ∧ eraseRP z = eraseRP z0 := by
  have h2 := congrArg (fun l => l[k]?) hE
  simp only [eraseRPs_getElem?, hz, Option.map_some] at h2
  cases h3 : (dropIds R L)[k]? with
  | none => rw [h3] at h2; cases h2
  | some z0 => rw [h3] at h2; exact ⟨z0, rfl, Option.some.inj h2⟩

theorem rel_mem (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (z : MergeItem) (hz : z ∈ L') :
    ∃ z0 ∈ L, z0.id ∉ R ∧ eraseRP z = eraseRP z0 := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hz
  obtain ⟨z0, h0, he⟩ := rel_getElem R L L' hE k z (by rw [List.getElem?_eq_getElem hk, e])
  have hm := List.mem_of_getElem? h0
  obtain ⟨hmL, hkeep⟩ := List.mem_filter.mp hm
  exact ⟨z0, hmL, fun h => by rw [keep_iff] at hkeep; exact hkeep h, he⟩

theorem rel_ids (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) :
    L'.map MergeItem.id = (dropIds R L).map MergeItem.id := by
  have := congrArg (List.map MergeItem.id) hE
  simpa [eraseRPs, Function.comp_def, eraseRP] using this

theorem rel_nodup (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (hnd : (L.map MergeItem.id).Nodup) :
    (L'.map MergeItem.id).Nodup := by
  rw [rel_ids R L L' hE]; exact hnd.sublist ((List.filter_sublist).map _)

theorem rel_mem_ids (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (q : EventId) (hq : q ∈ L.map MergeItem.id)
    (hqR : q ∉ R) : q ∈ L'.map MergeItem.id := by
  rw [rel_ids R L L' hE]
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, (keep_iff R x).mpr hqR⟩, rfl⟩

end EgWalker
