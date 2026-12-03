import EgWalker.Proofs.Clearing.SequentialClearing

/-!
# Full clearing: the scan on related record lists

Generalizes `loop_dropIds` (`TombstoneCompression.lean`) in two ways needed for
full tombstone clearing with concurrent insertions:

* the second list `L'` only agrees with `dropIds R L` **up to `rightParent`**
  (`eraseRPs L' = eraseRPs (dropIds R L)`), so the anchor comparisons are
  evaluated with `L'`'s own right parents;
* removed records may be reached by the scan, provided they are present (the
  basic scan stops there) and the record that takes their place in `L'` is
  present or absent (the cleared scan stops there too);
* the comparisons need to agree only on the scanned region: the records from
  the gap up to the first present record.

No reachability is used. No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem eraseRPs_length_rel (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) : L'.length = (dropIds R L).length := by
  have := congrArg List.length hE
  rwa [eraseRPs_length, eraseRPs_length] at this

theorem erase_getElem_rel (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (j : Nat) (y : MergeItem)
    (hy : L[j]? = some y) (hyR : y.id ∉ R) :
    ∃ y', L'[sig R L j]? = some y' ∧ eraseRP y' = eraseRP y := by
  have h1 := getElem_dropIds R L j y hy hyR
  have h2 := congrArg (fun l => l[sig R L j]?) hE
  simp only [eraseRPs_getElem?, h1, Option.map_some] at h2
  cases h3 : L'[sig R L j]? with
  | none => rw [h3] at h2; cases h2
  | some y' => rw [h3] at h2; exact ⟨y', rfl, Option.some.inj h2⟩

theorem eraseRP_id {x y : MergeItem} (h : eraseRP x = eraseRP y) : x.id = y.id := by
  have := congrArg MergeItem.id h; exact this
theorem eraseRP_count {x y : MergeItem} (h : eraseRP x = eraseRP y) :
    x.prepareCount = y.prepareCount := by
  have := congrArg MergeItem.prepareCount h; exact this
theorem eraseRP_ol {x y : MergeItem} (h : eraseRP x = eraseRP y) :
    x.originLeft = y.originLeft := by
  have := congrArg MergeItem.originLeft h; exact this
theorem eraseRP_eff {x y : MergeItem} (h : eraseRP x = eraseRP y) :
    x.effectVisible = y.effectVisible := by
  have := congrArg MergeItem.effectVisible h; exact this

/-- Records from index `i` up to (excluding) `j` are all prepare-invisible. -/
def Region (L : MergeItems) (i j : Nat) : Prop :=
  ∀ j' z, i ≤ j' → j' < j → L[j']? = some z → z.prepareCount = 0

theorem Region.succ_left {L : MergeItems} {i j : Nat} (h : Region L (i + 1) j)
    (hi : ∀ z, L[i]? = some z → z.prepareCount = 0) : Region L i j := by
  intro j' z h1 h2 h3
  rcases Nat.eq_or_lt_of_le h1 with he | hl
  · subst he; exact hi z h3
  · exact h j' z hl h2 h3

/-- **The scan loop on related lists.** -/
theorem loop_rel (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (n n' : MergeItem) (hn : n'.id = n.id)
    (left right left' right' : Nat) :
    ∀ f i d s, f = L.length - i →
      (∀ j y, i ≤ j → Region L i j → L[j]? = some y → y.id ∈ R →
          y.prepareCount ≠ 0 ∧ ∀ z, L'[sig R L j]? = some z → z.prepareCount ≠ 0) →
      (∀ j y y', i ≤ j → Region L i j → L[j]? = some y → y.prepareCount = 0 → y.id ∉ R →
        L'[sig R L j]? = some y' →
        (leftAnchorPosition L' y'.originLeft < left' ↔ leftAnchorPosition L y.originLeft < left) ∧
        (leftAnchorPosition L' y'.originLeft = left' ↔ leftAnchorPosition L y.originLeft = left) ∧
        (leftAnchorPosition L y.originLeft = left →
          (rightAnchorPosition L' y'.rightParent = right' ↔ rightAnchorPosition L y.rightParent = right) ∧
          (rightAnchorPosition L' y'.rightParent < right' ↔ rightAnchorPosition L y.rightParent < right))) →
      scanInsertionGap.loop L' n' left' right' (L'.length - sig R L i) (sig R L i) (sig R L d) s =
        sig R L (scanInsertionGap.loop L n left right f i d s) := by
  have hlen := eraseRPs_length_rel R L L' hE
  intro f
  induction f with
  | zero =>
      intro i d s hf _ _
      have hi : L.length ≤ i := by omega
      have hs : sig R L i = (dropIds R L).length := by
        rw [← sig_length]; unfold sig; rw [List.take_of_length_le hi, List.take_length]
      rw [hs, hlen, Nat.sub_self]; rfl
  | succ f ih =>
      intro i d s hf hT hcmp
      have hi : i < L.length := by omega
      have hget : L[i]? = some L[i] := List.getElem?_eq_getElem hi
      have hreg0 : Region L i i := fun j' z h1 h2 _ => absurd h2 (by omega)
      by_cases hyR : L[i].id ∈ R
      · obtain ⟨hc, hz⟩ := hT i L[i] (Nat.le_refl _) hreg0 hget hyR
        have hne : (L[i].prepareCount != 0) = true := by simp [hc]
        have hB : scanInsertionGap.loop L n left right (f + 1) i d s = d := by
          simp only [scanInsertionGap.loop, hget, hne, ite_true]
        rw [hB]
        cases hfl : L'.length - sig R L i with
        | zero => rfl
        | succ f' =>
            simp only [scanInsertionGap.loop]
            cases hz' : L'[sig R L i]? with
            | none => rfl
            | some z =>
                have := hz z hz'
                have hne' : (z.prepareCount != 0) = true := by simp [this]
                simp only [hne', ite_true]
      · obtain ⟨y', hy', hyy⟩ := erase_getElem_rel R L L' hE i L[i] hget hyR
        have hsucc := sig_succ_keep R L i L[i] hget hyR
        have hle : sig R L (i + 1) ≤ L'.length := by
          rw [hlen, ← sig_length]; exact sig_mono R L _ _ (by omega)
        have hfuel : L'.length - sig R L i = (L'.length - sig R L (i + 1)) + 1 := by omega
        rw [hfuel]
        have hcnt := eraseRP_count hyy
        have hid := eraseRP_id hyy
        by_cases hc : L[i].prepareCount = 0
        · obtain ⟨c1, c2, c34⟩ := hcmp i L[i] y' (Nat.le_refl _) hreg0 hget hc hyR hy'
          have hne : (L[i].prepareCount != 0) = false := by simp [hc]
          have hne' : (y'.prepareCount != 0) = false := by simp [hcnt, hc]
          have e2 : (leftAnchorPosition L' y'.originLeft == left') =
              (leftAnchorPosition L L[i].originLeft == left) := by
            apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact c2
          have hT' : ∀ j y, i + 1 ≤ j → Region L (i + 1) j → L[j]? = some y → y.id ∈ R →
              y.prepareCount ≠ 0 ∧ ∀ z, L'[sig R L j]? = some z → z.prepareCount ≠ 0 :=
            fun j y h1 h2 h3 h4 => hT j y (by omega)
              (h2.succ_left (fun z hz => by rw [hget] at hz; cases hz; exact hc)) h3 h4
          have hcmp' : ∀ j y y', i + 1 ≤ j → Region L (i + 1) j → L[j]? = some y →
              y.prepareCount = 0 → y.id ∉ R → L'[sig R L j]? = some y' →
              (leftAnchorPosition L' y'.originLeft < left' ↔ leftAnchorPosition L y.originLeft < left) ∧
              (leftAnchorPosition L' y'.originLeft = left' ↔ leftAnchorPosition L y.originLeft = left) ∧
              (leftAnchorPosition L y.originLeft = left →
                (rightAnchorPosition L' y'.rightParent = right' ↔ rightAnchorPosition L y.rightParent = right) ∧
                (rightAnchorPosition L' y'.rightParent < right' ↔ rightAnchorPosition L y.rightParent < right)) :=
            fun j y y' h1 h2 h3 h4 h5 h6 => hcmp j y y' (by omega)
              (h2.succ_left (fun z hz => by rw [hget] at hz; cases hz; exact hc)) h3 h4 h5 h6
          simp only [scanInsertionGap.loop, hget, hy', hne, hne', Bool.false_eq_true, ite_false,
            propext c1, e2, hn, hid]
          by_cases h1 : leftAnchorPosition L L[i].originLeft < left
          · simp only [h1, ite_true]
          · simp only [h1, ite_false]
            by_cases h2 : leftAnchorPosition L L[i].originLeft = left
            · obtain ⟨c3, c4⟩ := c34 h2
              have e3 : (rightAnchorPosition L' y'.rightParent == right') =
                  (rightAnchorPosition L L[i].rightParent == right) := by
                apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]; exact c3
              simp only [e3, propext c4]
              split
              · rfl
              · rw [← hsucc, sig_ite]
                exact ih (i + 1) _ _ (by omega) hT' hcmp'
            · have hb : (leftAnchorPosition L L[i].originLeft == left) = false := by simp [h2]
              simp only [hb, Bool.false_and, Bool.false_eq_true, ite_false]
              rw [← hsucc, sig_ite]
              exact ih (i + 1) _ _ (by omega) hT' hcmp'
        · have hne : (L[i].prepareCount != 0) = true := by simp [hc]
          have hne' : (y'.prepareCount != 0) = true := by simp [hcnt, hc]
          simp only [scanInsertionGap.loop, hget, hy', hne, hne', ite_true]

/-! ## Anchors only read IDs -/

theorem recordIndexOfId_erase (L : MergeItems) (w : EventId) :
    recordIndexOfId (eraseRPs L) w = recordIndexOfId L w := by
  unfold recordIndexOfId
  rw [eraseRPs_length]
  congr 1
  funext i
  rw [eraseRPs_getElem?]
  cases L[i]? <;> rfl

theorem leftAnchor_erase (L : MergeItems) (w : Option EventId) :
    leftAnchorPosition (eraseRPs L) w = leftAnchorPosition L w := by
  cases w <;> simp [leftAnchorPosition, recordIndexOfId_erase, eraseRPs_length]

theorem rightAnchor_erase (L : MergeItems) (w : Option EventId) :
    rightAnchorPosition (eraseRPs L) w = rightAnchorPosition L w := by
  cases w <;> simp [rightAnchorPosition, recordIndexOfId_erase, eraseRPs_length]

theorem leftAnchor_rel (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (w : Option EventId) :
    leftAnchorPosition L' w = leftAnchorPosition (dropIds R L) w := by
  rw [← leftAnchor_erase L', hE, leftAnchor_erase]

theorem rightAnchor_rel (R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (w : Option EventId) :
    rightAnchorPosition L' w = rightAnchorPosition (dropIds R L) w := by
  rw [← rightAnchor_erase L', hE, rightAnchor_erase]

theorem recordIndexOfId_getElem (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (k : Nat) (x : MergeItem) (hx : L[k]? = some x) : recordIndexOfId L x.id = some k := by
  have hk : k < L.length := by
    rcases Nat.lt_or_ge k L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  have hkx : L[k] = x := by rw [List.getElem?_eq_getElem hk] at hx; exact Option.some.inj hx
  have hsplit : L.map MergeItem.id = (L.take k).map MergeItem.id ++ x.id :: (L.drop (k + 1)).map MergeItem.id := by
    rw [← List.map_cons, ← List.map_append]
    congr 1
    rw [← hkx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [recordIndexOfId_split L hnd _ _ x.id hsplit]
  simp [Nat.min_eq_left (Nat.le_of_lt hk)]

theorem rightAnchor_getElem (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (k : Nat) (x : MergeItem) (hx : L[k]? = some x) : rightAnchorPosition L (some x.id) = k := by
  simp [rightAnchorPosition, recordIndexOfId_getElem L hnd k x hx]

theorem rightAnchor_mem_lt (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (q : EventId) (hq : q ∈ L.map MergeItem.id) : rightAnchorPosition L (some q) < L.length := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  rw [rightAnchor_getElem L hnd k x (by rw [List.getElem?_eq_getElem hk, hkx])]; exact hk

/-! ## The far right parent of an origin

For an origin `l`, let `d` be the first *old* record (ID in `O`) after `l`. A
new insertion with origin `l` whose first present record is old gets the right
parent `farRP O L l`: `d` if `d` has origin `l`, else none. Clearing old
tombstones can change `d`, and with it the far right parent; near right parents
(new records before `d`) are unaffected. -/

/-- The first old record (ID in `O`) at or after the left anchor of origin `l`. -/
def nextOld (O : List EventId) (L : MergeItems) (l : Option EventId) : Option MergeItem :=
  (L.drop (leftAnchorPosition L l)).find? (fun x => O.contains x.id)

/-- The *far* right parent for origin `l`: the next old record after the
    origin, provided it has the same origin (otherwise `none`). Clearing
    tombstones may change it, which is why right parents are compared only
    up to class (`Cls`). -/
def farRP (O : List EventId) (L : MergeItems) (l : Option EventId) : Option EventId :=
  match nextOld O L l with
  | some d => if d.originLeft == l then some d.id else none
  | none => none

/-- `q` lies before the next old record after the gap of `l`. -/
def BeforeNext (O : List EventId) (L : MergeItems) (l : Option EventId) (q : EventId) : Prop :=
  ∀ d, nextOld O L l = some d → rightAnchorPosition L (some q) < rightAnchorPosition L (some d.id)

/-- The far right parent is the old record found by `nextOld`, at its index. -/
theorem farRP_some (O : List EventId) (L : MergeItems) (l : Option EventId) (d : EventId)
    (h : farRP O L l = some d) :
    ∃ j z, L[j]? = some z ∧ z.id = d ∧ z.id ∈ O ∧ leftAnchorPosition L l ≤ j := by
  unfold farRP at h
  cases hn : nextOld O L l with
  | none => rw [hn] at h; cases h
  | some z =>
      rw [hn] at h
      simp only at h
      split at h
      · cases h
        unfold nextOld at hn
        obtain ⟨hz, as, bs, hsplit, _⟩ := List.find?_eq_some_iff_append.mp hn
        refine ⟨leftAnchorPosition L l + as.length, z, ?_, rfl, mem_of_contains hz, by omega⟩
        rw [← List.getElem?_drop, hsplit]; simp
      · cases h

/-- A near right parent comes strictly before the far right parent. -/
theorem near_lt_far (O : List EventId) (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup)
    (l : Option EventId) (q : EventId) (hq : q ∈ L.map MergeItem.id) (hb : BeforeNext O L l q) :
    rightAnchorPosition L (some q) < rightAnchorPosition L (farRP O L l) := by
  cases hf : farRP O L l with
  | none => exact rightAnchor_mem_lt L hnd q hq
  | some d =>
      unfold farRP at hf
      cases hn : nextOld O L l with
      | none => rw [hn] at hf; cases hf
      | some z =>
          rw [hn] at hf
          simp only at hf
          split at hf
          · cases hf; exact hb z hn
          · cases hf

/-- The class of a right parent pair `(r, r')` (basic, cleared) for origin `l`:
    both far, or equal and near. A near `none` is allowed only for a new origin. -/
def Cls (O : List EventId) (L L' : MergeItems) (l : Option EventId) (r r' : Option EventId) : Prop :=
  (r = farRP O L l ∧ r' = farRP O L' l) ∨
    (r' = r ∧ ((r = none ∧ ∃ w, l = some w ∧ w ∉ O) ∨
      (∃ q, r = some q ∧ q ∉ O ∧ q ∈ L.map MergeItem.id ∧ BeforeNext O L l q ∧ BeforeNext O L' l q)))

/-- **Right-anchor comparisons agree for two right parents of the same class.** -/
theorem cls_cmp (O R : List EventId) (L L' : MergeItems)
    (hE : eraseRPs L' = eraseRPs (dropIds R L)) (hnd : (L.map MergeItem.id).Nodup)
    (hRO : ∀ x ∈ R, x ∈ O) (l : Option EventId)
    (hfarNew : ∀ w, l = some w → w ∉ O → farRP O L l = none ∧ farRP O L' l = none)
    (r1 r1' r2 r2' : Option EventId) (h1 : Cls O L L' l r1 r1') (h2 : Cls O L L' l r2 r2') :
    (rightAnchorPosition L' r1' = rightAnchorPosition L' r2' ↔
        rightAnchorPosition L r1 = rightAnchorPosition L r2) ∧
      (rightAnchorPosition L' r1' < rightAnchorPosition L' r2' ↔
        rightAnchorPosition L r1 < rightAnchorPosition L r2) := by
  have hndD : ((dropIds R L).map MergeItem.id).Nodup := hnd.sublist ((List.filter_sublist).map _)
  have hnd' : (L'.map MergeItem.id).Nodup := by
    have : L'.map MergeItem.id = (dropIds R L).map MergeItem.id := by
      have := congrArg (List.map MergeItem.id) hE
      simpa [eraseRPs, Function.comp_def, eraseRP] using this
    rw [this]; exact hndD
  have hlen' := eraseRPs_length_rel R L L' hE
  -- a near record is a record of the cleared list
  have memC : ∀ q, q ∉ O → q ∈ L.map MergeItem.id → q ∈ L'.map MergeItem.id := by
    intro q hqO hq
    have : L'.map MergeItem.id = (dropIds R L).map MergeItem.id := by
      have := congrArg (List.map MergeItem.id) hE
      simpa [eraseRPs, Function.comp_def, eraseRP] using this
    rw [this]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, (keep_iff R x).mpr (fun h => hqO (hRO _ h))⟩, rfl⟩
  -- two near records compare the same way in both lists
  have nearNear : ∀ q1 q2, q1 ∉ O → q2 ∉ O →
      (rightAnchorPosition L' (some q1) = rightAnchorPosition L' (some q2) ↔
          rightAnchorPosition L (some q1) = rightAnchorPosition L (some q2)) ∧
        (rightAnchorPosition L' (some q1) < rightAnchorPosition L' (some q2) ↔
          rightAnchorPosition L (some q1) < rightAnchorPosition L (some q2)) := by
    intro q1 q2 h1O h2O
    rw [rightAnchor_rel R L L' hE, rightAnchor_rel R L L' hE]
    have ok1 : OkOrigin R (some q1) := fun v hv h => h1O (by cases hv; exact hRO _ h)
    have ok2 : OkOrigin R (some q2) := fun v hv h => h2O (by cases hv; exact hRO _ h)
    obtain ⟨a, b⟩ := rightAnchor_cmp R L hnd (some q1) (some q2) ok1 ok2
    exact ⟨b, a⟩
  -- the value of a class member: far, `none`, or a near record
  rcases h1 with ⟨e1, e1'⟩ | ⟨e1', hn1⟩ <;> rcases h2 with ⟨e2, e2'⟩ | ⟨e2', hn2⟩
  · subst e1 e1' e2 e2'; exact cmp_of_eq rfl rfl
  · -- far vs near
    subst e1 e1' e2'
    rcases hn2 with ⟨rfl, w, rfl, hwO⟩ | ⟨q, rfl, hqO, hqL, hb, hb'⟩
    · obtain ⟨f1, f2⟩ := hfarNew w rfl hwO
      rw [f1, f2]; exact cmp_of_eq rfl rfl
    · exact cmp_of_gt (near_lt_far O L hnd l q hqL hb)
        (near_lt_far O L' hnd' l q (memC q hqO hqL) hb')
  · -- near vs far
    subst e1' e2 e2'
    rcases hn1 with ⟨rfl, w, rfl, hwO⟩ | ⟨q, rfl, hqO, hqL, hb, hb'⟩
    · obtain ⟨f1, f2⟩ := hfarNew w rfl hwO
      rw [f1, f2]; exact cmp_of_eq rfl rfl
    · exact cmp_of_lt (near_lt_far O L hnd l q hqL hb)
        (near_lt_far O L' hnd' l q (memC q hqO hqL) hb')
  · subst e1' e2'
    rcases hn1 with ⟨rfl, _⟩ | ⟨q1, rfl, hq1O, hq1L, _, _⟩ <;>
      rcases hn2 with ⟨rfl, _⟩ | ⟨q2, rfl, hq2O, hq2L, _, _⟩
    · exact cmp_of_eq rfl rfl
    · simp only [rightAnchorPosition]
      exact cmp_of_gt (by simpa [rightAnchorPosition] using rightAnchor_mem_lt L hnd q2 hq2L)
        (by simpa [rightAnchorPosition] using rightAnchor_mem_lt L' hnd' q2 (memC q2 hq2O hq2L))
    · simp only [rightAnchorPosition]
      exact cmp_of_lt (by simpa [rightAnchorPosition] using rightAnchor_mem_lt L hnd q1 hq1L)
        (by simpa [rightAnchorPosition] using rightAnchor_mem_lt L' hnd' q1 (memC q1 hq1O hq1L))
    · exact nearNear q1 q2 hq1O hq2O

end EgWalker
