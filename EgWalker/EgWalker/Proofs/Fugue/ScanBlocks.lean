import EgWalker.InsertionIntegration
import EgWalker.Proofs.Basic.EventIdLemmas

/-!
# B2: the scan over whole subtree blocks

A pure lemma about the executable `scanInsertionGap` loop. It generalizes
`scan_loop_siblings` from single siblings to *blocks*: segments `U ++ c :: W`
shaped like a Fugue subtree `S(c)`. Here `U` is the left part, `c` the subtree root,
and `W` the right part, described only through the scan's anchor values:

* every record has prepare count 0;
* records of `U` have left anchor `≥ left`, and those with left anchor `= left`
  have right anchor `< right`; the first record of `U` has left anchor `= left`;
* `c` has left anchor `= left`;
* records of `W` have left anchor `> left`.

A **skip block** has `right < aR c`, or `aR c = right` and `c < n`. The scan
passes over it, and its destination advances to the block's end.

A **stop block** has `aR c = right` and `n < c`. The scan returns the block's
start.

`scanInsertionGap_blocks`: if the records after the gap are skip blocks,
followed by the end of the list, a present record, a record with left anchor
`< left`, or a stop block, then the new record is placed directly after the
skip blocks.

No reachability is used. No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

section
variable (L : MergeItems) (n : MergeItem) (left right : Nat)

local notation "aL" o => leftAnchorPosition L (MergeItem.originLeft o)
local notation "aR" o => rightAnchorPosition L (MergeItem.rightParent o)

/-- One scan step over a count-0 record that does not stop the scan. -/
theorem loop_step (f i d : Nat) (s : Bool) (o : MergeItem) (hget : L[i]? = some o)
    (hcnt : o.prepareCount = 0) (hge : left ≤ aL o)
    (hns : ¬ ((aL o) = left ∧ (aR o) = right ∧ eventIdLess n.id o.id = true)) :
    scanInsertionGap.loop L n left right (f + 1) i d s =
      scanInsertionGap.loop L n left right f (i + 1)
        (if (if (aL o) = left then decide ((aR o) < right) else s) = true then d else i + 1)
        (if (aL o) = left then decide ((aR o) < right) else s) := by
  have hne : (o.prepareCount != 0) = false := by simp [hcnt]
  have hlt : ¬ ((aL o) < left) := by omega
  simp only [scanInsertionGap.loop, hget, hne, Bool.false_eq_true, ite_false, hlt]
  by_cases h1 : (aL o) = left
  · by_cases h2 : (aR o) = right
    · have h3 : eventIdLess n.id o.id = false := by
        cases h : eventIdLess n.id o.id
        · rfl
        · exact absurd ⟨h1, h2, h⟩ hns
      simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem drop_succ_of_cons (i : Nat) (o : MergeItem) (tl : MergeItems)
    (h : L.drop i = o :: tl) : L[i]? = some o ∧ L.drop (i + 1) = tl := by
  constructor
  · rw [← List.head?_drop, h]; rfl
  · rw [← List.drop_drop, h]; rfl

/-- While `scanning` is true, records of a left part keep it true and keep the destination. -/
theorem loop_U_true (rest : MergeItems) :
    ∀ (U : MergeItems) (i d f : Nat), L.drop i = U ++ rest → U.length ≤ f →
      (∀ u ∈ U, u.prepareCount = 0 ∧ left ≤ (aL u) ∧ ((aL u) = left → (aR u) < right)) →
      scanInsertionGap.loop L n left right f i d true =
        scanInsertionGap.loop L n left right (f - U.length) (i + U.length) d true := by
  intro U
  induction U with
  | nil => intro i d f _ _ _; simp
  | cons u U ih =>
      intro i d f hdrop hf hU
      obtain ⟨hc, hge, heq⟩ := hU u (List.mem_cons_self ..)
      obtain ⟨hget, hdrop'⟩ := drop_succ_of_cons L i u (U ++ rest) (by rw [hdrop]; rfl)
      cases f with
      | zero => simp at hf
      | succ f =>
          rw [loop_step L n left right f i d true u hget hc hge (by
            rintro ⟨h1, h2, _⟩; have := heq h1; omega)]
          have hs : (if (aL u) = left then decide ((aR u) < right) else true) = true := by
            by_cases h1 : (aL u) = left
            · simp [h1, heq h1]
            · simp [h1]
          rw [hs]
          simp only [ite_true]
          rw [ih (i + 1) d f hdrop' (by simp at hf; omega)
            (fun u' hu' => hU u' (List.mem_cons_of_mem _ hu'))]
          simp only [List.length_cons]
          congr 1 <;> omega

/-- A left part never stops the scan; it leaves some destination and flag. -/
theorem loop_U_any (rest : MergeItems) :
    ∀ (U : MergeItems) (i d f : Nat) (s : Bool), L.drop i = U ++ rest → U.length ≤ f →
      (∀ u ∈ U, u.prepareCount = 0 ∧ left ≤ (aL u) ∧ ((aL u) = left → (aR u) < right)) →
      ∃ d' s', scanInsertionGap.loop L n left right f i d s =
        scanInsertionGap.loop L n left right (f - U.length) (i + U.length) d' s' := by
  intro U
  induction U with
  | nil => intro i d f s _ _ _; exact ⟨d, s, by simp⟩
  | cons u U ih =>
      intro i d f s hdrop hf hU
      obtain ⟨hc, hge, heq⟩ := hU u (List.mem_cons_self ..)
      obtain ⟨hget, hdrop'⟩ := drop_succ_of_cons L i u (U ++ rest) (by rw [hdrop]; rfl)
      cases f with
      | zero => simp at hf
      | succ f =>
          rw [loop_step L n left right f i d s u hget hc hge (by
            rintro ⟨h1, h2, _⟩; have := heq h1; omega)]
          obtain ⟨d', s', h⟩ := ih (i + 1) _ f _ hdrop' (by simp at hf; omega)
            (fun u' hu' => hU u' (List.mem_cons_of_mem _ hu'))
          refine ⟨d', s', ?_⟩
          rw [h]
          simp only [List.length_cons]
          congr 1 <;> omega

/-- A right part, entered with `scanning = false`, advances the destination to its end. -/
theorem loop_W (rest : MergeItems) :
    ∀ (W : MergeItems) (i f : Nat), L.drop i = W ++ rest → W.length ≤ f →
      (∀ w ∈ W, w.prepareCount = 0 ∧ left < (aL w)) →
      scanInsertionGap.loop L n left right f i i false =
        scanInsertionGap.loop L n left right (f - W.length) (i + W.length) (i + W.length) false := by
  intro W
  induction W with
  | nil => intro i f _ _ _; simp
  | cons w W ih =>
      intro i f hdrop hf hW
      obtain ⟨hc, hgt⟩ := hW w (List.mem_cons_self ..)
      obtain ⟨hget, hdrop'⟩ := drop_succ_of_cons L i w (W ++ rest) (by rw [hdrop]; rfl)
      cases f with
      | zero => simp at hf
      | succ f =>
          rw [loop_step L n left right f i i false w hget hc (by omega) (by
            rintro ⟨h1, _, _⟩; omega)]
          have h1 : ¬ (aL w) = left := by omega
          simp only [h1, ite_false, Bool.false_eq_true]
          rw [ih (i + 1) f hdrop' (by simp at hf; omega)
            (fun w' hw' => hW w' (List.mem_cons_of_mem _ hw'))]
          simp only [List.length_cons]
          congr 1 <;> omega

/-- The shape shared by skip and stop blocks. -/
structure BlockShape (U : MergeItems) (c : MergeItem) (W : MergeItems) : Prop where
  u_ok : ∀ u ∈ U, u.prepareCount = 0 ∧ left ≤ (aL u) ∧ ((aL u) = left → (aR u) < right)
  u_head : ∀ u, U.head? = some u → (aL u) = left
  c_cnt : c.prepareCount = 0
  c_left : (aL c) = left
  w_ok : ∀ w ∈ W, w.prepareCount = 0 ∧ left < (aL w)

def SkipBlock (blk : MergeItems) : Prop :=
  ∃ U c W, blk = U ++ c :: W ∧ BlockShape L left right U c W ∧
    (right < (aR c) ∨ ((aR c) = right ∧ eventIdLess c.id n.id = true))

def StopBlock (blk : MergeItems) : Prop :=
  ∃ U c W, blk = U ++ c :: W ∧ BlockShape L left right U c W ∧
    (aR c) = right ∧ eventIdLess n.id c.id = true

/-- The scan passes over a skip block, from any destination and flag. -/
theorem loop_skip (rest blk : MergeItems) (i d f : Nat) (s : Bool)
    (hdrop : L.drop i = blk ++ rest) (hf : blk.length ≤ f) (hb : SkipBlock L n left right blk) :
    scanInsertionGap.loop L n left right f i d s =
      scanInsertionGap.loop L n left right (f - blk.length) (i + blk.length)
        (i + blk.length) false := by
  obtain ⟨U, c, W, rfl, hs, hc⟩ := hb
  have hdU : L.drop i = U ++ (c :: (W ++ rest)) := by rw [hdrop]; simp
  obtain ⟨d', s', hU⟩ := loop_U_any L n left right _ U i d f s hdU (by simp at hf; omega) hs.u_ok
  rw [hU]
  have hdc : L.drop (i + U.length) = c :: (W ++ rest) := by
    rw [← List.drop_drop, hdU, List.drop_left]
  obtain ⟨hget, hdW⟩ := drop_succ_of_cons L _ c _ hdc
  have hf1 : f - U.length = (f - U.length - 1) + 1 := by simp at hf; omega
  rw [hf1, loop_step L n left right _ _ d' s' c hget hs.c_cnt (Nat.le_of_eq hs.c_left.symm) (by
    rintro ⟨_, h2, h3⟩
    rcases hc with hc | ⟨_, hc⟩
    · omega
    · rw [eventIdLess_asymm _ _ hc] at h3; cases h3)]
  have hnot : decide ((aR c) < right) = false := by
    rcases hc with hc | ⟨hc, _⟩ <;> simp <;> omega
  simp only [hs.c_left, ite_true, hnot, Bool.false_eq_true, ite_false]
  rw [loop_W L n left right rest W _ _ hdW (by simp at hf; omega) hs.w_ok]
  simp only [List.length_append, List.length_cons]
  congr 1 <;> omega

/-- The scan returns the start of a stop block. -/
theorem loop_stop (rest blk : MergeItems) (i f : Nat)
    (hdrop : L.drop i = blk ++ rest) (hf : blk.length ≤ f) (hb : StopBlock L n left right blk) :
    scanInsertionGap.loop L n left right f i i false = i := by
  obtain ⟨U, c, W, rfl, hs, hR, hlt⟩ := hb
  have hdU : L.drop i = U ++ (c :: (W ++ rest)) := by rw [hdrop]; simp
  have hdc : L.drop (i + U.length) = c :: (W ++ rest) := by
    rw [← List.drop_drop, hdU, List.drop_left]
  obtain ⟨hget, _⟩ := drop_succ_of_cons L _ c _ hdc
  have hcstop : ∀ g d s, scanInsertionGap.loop L n left right (g + 1) (i + U.length) d s = d := by
    intro g d s
    have hne : (c.prepareCount != 0) = false := by simp [hs.c_cnt]
    simp [scanInsertionGap.loop, hget, hne, hs.c_left, hR, hlt]
  cases U with
  | nil =>
      have hf1 : f = (f - 1) + 1 := by simp at hf; omega
      rw [hf1]; simpa using hcstop (f - 1) i false
  | cons u U' =>
      obtain ⟨hc, hge, heq⟩ := hs.u_ok u (List.mem_cons_self ..)
      have hul : (aL u) = left := hs.u_head u rfl
      obtain ⟨hgetu, hdrop'⟩ := drop_succ_of_cons L i u (U' ++ (c :: (W ++ rest)))
        (by rw [hdU]; rfl)
      have hf1 : f = (f - 1) + 1 := by simp at hf; omega
      rw [hf1, loop_step L n left right _ i i false u hgetu hc hge (by
        rintro ⟨h1, h2, _⟩; have := heq h1; omega)]
      have hs' : (if (aL u) = left then decide ((aR u) < right) else false) = true := by
        simp [hul, heq hul]
      rw [hs']
      simp only [ite_true]
      rw [loop_U_true L n left right _ U' (i + 1) i (f - 1) hdrop' (by simp at hf; omega)
        (fun u' hu' => hs.u_ok u' (List.mem_cons_of_mem _ hu'))]
      have hidx : i + 1 + U'.length = i + (u :: U').length := by simp; omega
      have hf2 : f - 1 - U'.length = (f - 1 - U'.length - 1) + 1 := by simp at hf; omega
      rw [hidx, hf2, hcstop]

/-- What may follow the skip blocks: the scan stops there. -/
def ScanStops (rest : MergeItems) : Prop :=
  rest = [] ∨
  (∃ o tl, rest = o :: tl ∧ (o.prepareCount ≠ 0 ∨ (aL o) < left)) ∨
  (∃ blk tl, rest = blk ++ tl ∧ StopBlock L n left right blk)

theorem loop_stops (rest : MergeItems) (i f : Nat) (hdrop : L.drop i = rest)
    (hf : rest.length ≤ f) (hr : ScanStops L n left right rest) :
    scanInsertionGap.loop L n left right f i i false = i := by
  rcases hr with rfl | ⟨o, tl, rfl, ho⟩ | ⟨blk, tl, rfl, hb⟩
  · cases f with
    | zero => rfl
    | succ f =>
        have : L[i]? = none := by rw [← List.head?_drop, hdrop]; rfl
        simp [scanInsertionGap.loop, this]
  · obtain ⟨hget, _⟩ := drop_succ_of_cons L i o tl hdrop
    cases f with
    | zero => simp at hf
    | succ f =>
        rcases ho with hc | hl
        · have : (o.prepareCount != 0) = true := by simp [hc]
          simp [scanInsertionGap.loop, hget, this]
        · by_cases hc : o.prepareCount = 0
          · have : (o.prepareCount != 0) = false := by simp [hc]
            simp [scanInsertionGap.loop, hget, this, hl]
          · have : (o.prepareCount != 0) = true := by simp [hc]
            simp [scanInsertionGap.loop, hget, this]
  · exact loop_stop L n left right tl blk i f hdrop (by simp at hf; omega) hb

theorem loop_blocks (rest : MergeItems) (hr : ScanStops L n left right rest) :
    ∀ (blocks : List MergeItems) (i d f : Nat) (s : Bool), L.drop i = blocks.flatten ++ rest →
      (blocks.flatten ++ rest).length ≤ f → (∀ b ∈ blocks, SkipBlock L n left right b) →
      d = i → s = false →
      scanInsertionGap.loop L n left right f i d s = i + blocks.flatten.length := by
  intro blocks
  induction blocks with
  | nil =>
      intro i d f s hdrop hf _ hd hs
      rw [hd, hs]
      simpa using loop_stops L n left right rest i f (by simpa using hdrop) (by simpa using hf) hr
  | cons b bs ih =>
      intro i d f s hdrop hf hb hd hs
      have hdrop1 : L.drop i = b ++ (bs.flatten ++ rest) := by rw [hdrop]; simp
      rw [loop_skip L n left right _ b i d f s hdrop1 (by simp at hf ⊢; omega)
        (hb b (List.mem_cons_self ..))]
      have hdrop2 : L.drop (i + b.length) = bs.flatten ++ rest := by
        rw [← List.drop_drop, hdrop1, List.drop_left]
      rw [ih (i + b.length) _ _ _ hdrop2 (by simp at hf ⊢; omega)
        (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')) rfl rfl]
      simp; omega

end

/-- **Block integration.** If the records after the gap are skip blocks followed
    by a stopping configuration, the new record is placed right after the blocks. -/
theorem scanInsertionGap_blocks (L : MergeItems) (n : MergeItem) (g : Nat)
    (blocks : List MergeItems) (rest : MergeItems)
    (hdrop : L.drop g = blocks.flatten ++ rest)
    (hb : ∀ b ∈ blocks, SkipBlock L n (leftAnchorPosition L n.originLeft)
      (rightAnchorPosition L n.rightParent) b)
    (hr : ScanStops L n (leftAnchorPosition L n.originLeft)
      (rightAnchorPosition L n.rightParent) rest) :
    scanInsertionGap L n g = g + blocks.flatten.length := by
  unfold scanInsertionGap
  apply loop_blocks L n _ _ rest hr blocks g g _ false hdrop _ hb rfl rfl
  rw [← hdrop]; simp

/-! ## The scan stops at or before any present record -/

theorem scan_loop_le_present (items : MergeItems) (n : MergeItem) (left right k : Nat)
    (y : MergeItem) (hy : items[k]? = some y) (hyc : y.prepareCount ≠ 0) :
    ∀ fuel i d s, d ≤ i → i ≤ k →
      scanInsertionGap.loop items n left right fuel i d s ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro i d s hd hi; simp [scanInsertionGap.loop]; omega
  | succ f ih =>
      intro i d s hd hi
      simp only [scanInsertionGap.loop]
      cases hget : items[i]? with
      | none => simp only; omega
      | some o =>
          simp only
          by_cases hoc : o.prepareCount = 0
          · have hik : i < k := by
              rcases Nat.lt_or_ge i k with h | h
              · exact h
              · have : i = k := by omega
                subst this; rw [hy] at hget; cases hget; exact absurd hoc hyc
            have hne : (o.prepareCount != 0) = false := by simp [hoc]
            rw [ite_eq_right (by simp [hne])]
            split
            · omega
            · split
              · omega
              · apply ih
                · exact ite_le_of (by omega) (by omega)
                · omega
          · have : (o.prepareCount != 0) = true := by simp [hoc]
            rw [ite_eq_left this]; omega

/-- **The scan stops at or before any present record after the gap.** -/
theorem scan_le_present (items : MergeItems) (n : MergeItem) (start k : Nat) (y : MergeItem)
    (hk : start ≤ k) (hy : items[k]? = some y) (hyc : y.prepareCount ≠ 0) :
    scanInsertionGap items n start ≤ k := by
  unfold scanInsertionGap
  exact scan_loop_le_present items n _ _ k y hy hyc _ start start false (Nat.le_refl _) hk

end EgWalker
