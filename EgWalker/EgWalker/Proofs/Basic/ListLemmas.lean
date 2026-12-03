
/-!
# Generic list lemmas

Facts about `List` (`insertIdx`, `filter`, `find?`, `take`/`drop`,
`Nodup`, `flatMap`, monadic folds) that mention nothing specific to Eg-walker.
They were previously proved next to their first use, scattered through the
proof modules. Collecting them here keeps the domain proofs focused on
Eg-walker and lets every module use them without importing unrelated proofs.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Inserting into a list (`insertIdx`) -/

theorem insertIdx_take_drop {α} : ∀ (l : List α) (n : Nat) (x : α), n ≤ l.length →
    l.insertIdx n x = l.take n ++ x :: l.drop n
  | l, 0, x, _ => by simp
  | [], n+1, x, h => by simp at h
  | b :: l, n+1, x, h => by
      simp only [List.length_cons] at h
      rw [List.insertIdx_succ_cons, insertIdx_take_drop l n x (by omega)]
      simp

/--
An element in a list after positional insertion is
either the newly inserted element or was already present.
-/
theorem mem_insertIdx_cases
    {α : Type}
    (xs : List α)
    (index : Nat)
    (a x : α)
    (hmem : x ∈ xs.insertIdx index a) :
    x = a ∨ x ∈ xs := by
  induction xs generalizing index with
  | nil =>
      cases index with
      | zero =>
          change x ∈ [a] at hmem
          simp at hmem
          exact Or.inl hmem
      | succ n =>
          change x ∈ ([] : List α) at hmem
          cases hmem
  | cons head rest ih =>
      cases index with
      | zero =>
          change x ∈ a :: head :: rest at hmem
          simp only [List.mem_cons] at hmem
          cases hmem with
          | inl heq =>
              exact Or.inl heq
          | inr hrest =>
              exact Or.inr (List.mem_cons.mpr hrest)
      | succ n =>
          change x ∈ head :: rest.insertIdx n a at hmem
          simp only [List.mem_cons] at hmem
          cases hmem with
          | inl heq =>
              exact Or.inr
                (List.mem_cons.mpr (Or.inl heq))
          | inr hrest =>
              cases ih n hrest with
              | inl heq =>
                  exact Or.inl heq
              | inr htail =>
                  exact Or.inr
                    (List.mem_cons.mpr (Or.inr htail))

/--
Inserting a fresh element at any position preserves
the absence of duplicates.
-/
theorem nodup_insertIdx_fresh
    {α : Type}
    (xs : List α)
    (a : α)
    (index : Nat)
    (hunique : xs.Nodup)
    (hfresh : a ∉ xs) :
    (xs.insertIdx index a).Nodup := by
  induction xs generalizing index with
  | nil =>
      cases index with
      | zero =>
          change ([a] : List α).Nodup
          simp
      | succ n =>
          change ([] : List α).Nodup
          simp
  | cons head rest ih =>
      have hhead : head ∉ rest :=
        (List.nodup_cons.mp hunique).1
      have hrest : rest.Nodup :=
        (List.nodup_cons.mp hunique).2
      have hfreshRest : a ∉ rest := by
        intro hmem
        apply hfresh
        exact List.mem_cons.mpr (Or.inr hmem)
      cases index with
      | zero =>
          change (a :: head :: rest).Nodup
          simp only [List.nodup_cons]
          exact ⟨hfresh, (List.nodup_cons.mp hunique)⟩
      | succ n =>
          change (head :: rest.insertIdx n a).Nodup
          simp only [List.nodup_cons]
          constructor
          · intro hmem
            cases mem_insertIdx_cases
                rest n a head hmem with
            | inl heq =>
                apply hfresh
                exact List.mem_cons.mpr
                  (Or.inl heq.symm)
            | inr htail =>
                exact hhead htail
          · exact ih n hrest hfreshRest

/--
Mapping a function over a list commutes with
positional insertion.
-/
theorem map_insertIdx_custom
    {α β : Type}
    (f : α → β)
    (xs : List α)
    (index : Nat)
    (a : α) :
    (xs.insertIdx index a).map f =
      (xs.map f).insertIdx index (f a) := by
  induction xs generalizing index with
  | nil =>
      cases index <;> rfl
  | cons head rest ih =>
      cases index with
      | zero =>
          rfl
      | succ n =>
          change
            f head :: (rest.insertIdx n a).map f =
            f head :: (rest.map f).insertIdx n (f a)
          rw [ih n]

theorem map_insertIdx {α β} (f : α → β) : ∀ (l : List α) (n : Nat) (x : α),
    (l.insertIdx n x).map f = (l.map f).insertIdx n (f x)
  | l, 0, x => by simp
  | [], n+1, x => by simp
  | b :: l, n+1, x => by
      rw [List.insertIdx_succ_cons, List.map_cons, List.map_cons, List.insertIdx_succ_cons,
        map_insertIdx f l n x]

theorem map_insertIdx' {α β} (f : α → β) (l : List α) (d : Nat) (x : α) (hd : d ≤ l.length) :
    (l.insertIdx d x).map f = (l.map f).insertIdx d (f x) := by
  rw [insertIdx_take_drop l d x hd, insertIdx_take_drop (l.map f) d (f x) (by simpa using hd)]
  simp [List.map_take, List.map_drop]

theorem sublist_insertIdx {α} (l : List α) (d : Nat) (x : α) (hd : d ≤ l.length) :
    l.Sublist (l.insertIdx d x) := by
  rw [insertIdx_take_drop l d x hd]
  conv => lhs; rw [← List.take_append_drop d l]
  exact List.Sublist.append_left (List.sublist_cons_self _ _) _

theorem getElem?_insertIdx_self {α} (L : List α) (d : Nat) (m : α) (hd : d ≤ L.length) :
    (L.insertIdx d m)[d]? = some m := by
  rw [List.getElem?_insertIdx]; simp [hd]

theorem insertIdx_append_le {α} (A C : List α) (p : Nat) (z : α) (hp : p ≤ A.length) :
    (A ++ C).insertIdx p z = A.insertIdx p z ++ C := by
  rw [insertIdx_take_drop _ _ _ (by simp; omega), insertIdx_take_drop _ _ _ hp,
    List.take_append_of_le_length hp, List.drop_append_of_le_length hp]
  simp

theorem insertIdx_append_gt {α} (A C : List α) (p : Nat) (z : α) (hp : A.length < p) :
    (A ++ C).insertIdx p z = A ++ C.insertIdx (p - A.length) z := by
  induction A generalizing p with
  | nil => simp
  | cons x A ih =>
      cases p with
      | zero => simp at hp
      | succ p =>
          rw [List.cons_append, List.insertIdx_succ_cons, ih p (by simp at hp; omega)]
          simp

/-- `insertIdx` commutes with removal, at the corresponding position. -/
theorem filter_insertIdx {α} (q : α → Bool) (l : List α) (d : Nat) (n : α) (hn : q n = true)
    (hd : d ≤ l.length) :
    (l.insertIdx d n).filter q = (l.filter q).insertIdx ((l.take d).filter q).length n := by
  rw [insertIdx_take_drop l d n hd]
  have hlen : ((l.take d).filter q).length ≤ (l.filter q).length := by
    conv => rhs; rw [← List.take_append_drop d l]
    rw [List.filter_append, List.length_append]; omega
  have hAB : l.filter q = (l.take d).filter q ++ (l.drop d).filter q := by
    rw [← List.filter_append, List.take_append_drop]
  rw [insertIdx_take_drop _ _ _ hlen, hAB, List.take_left, List.drop_left, List.filter_append,
    List.filter_cons, ite_eq_left hn]

theorem filter_insertIdx_false {α} (f : α → Bool) (x : α) (hx : f x = false) :
    ∀ (l : List α) (n : Nat), (l.insertIdx n x).filter f = l.filter f
  | l, 0 => by simp [hx]
  | [], n+1 => by simp
  | b :: l, n+1 => by
      rw [List.insertIdx_succ_cons, List.filter_cons, List.filter_cons,
        filter_insertIdx_false f x hx l n]

theorem filter_insertIdx_false' {α} (f : α → Bool) (z : α) (hz : f z = false) :
    ∀ (l : List α) (p : Nat), (l.insertIdx p z).filter f = l.filter f :=
  filter_insertIdx_false f z hz

theorem find_insertIdx_false {α} (f : α → Bool) (z : α) (hz : f z = false) :
    ∀ (l : List α) (p : Nat), (l.insertIdx p z).find? f = l.find? f
  | l, 0 => by simp [hz]
  | [], p+1 => by simp
  | b :: l, p+1 => by
      rw [List.insertIdx_succ_cons, List.find?_cons, List.find?_cons,
        find_insertIdx_false f z hz l p]

/-! ## Filtering and counting -/

/--
Filtering a list produces a sublist of the original list.

This provides a general ordering result for the
advance and retreat schedulers. Filtering can remove
events but cannot reorder the events it retains.
-/
theorem filter_preserves_sublist
    {α : Type}
    (events : List α)
    (p : α → Bool) :
    (events.filter p).Sublist events := by
  induction events with
  | nil =>
      exact List.Sublist.slnil
  | cons event rest ih =>
      cases hp : p event with
      | false =>
          simp [hp]
      | true =>
          simp [hp]

theorem filter_length_zero_of {α} (L : List α) (p : α → Bool)
    (h : ∀ d ∈ L, p d = false) : (L.filter p).length = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      have ha := h a (List.mem_cons_self ..)
      simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]
      exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem filter_length_or {α} (L : List α) (p q r : α → Bool)
    (hp : ∀ x ∈ L, p x = (q x || r x))
    (hex : ∀ x ∈ L, q x = true → r x = false) :
    (L.filter p).length = (L.filter q).length + (L.filter r).length := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
      have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (fun y hy => hex y (List.mem_cons_of_mem _ hy))
      have hpx := hp x (List.mem_cons_self ..)
      have hexx := hex x (List.mem_cons_self ..)
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      cases hq : q x <;> cases hr : r x
      · simp only [hpx, hq, hr, Bool.or_self, Bool.false_eq_true, ite_false]; exact ih'
      · simp only [hpx, hq, hr, Bool.false_or, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons]; omega
      · simp only [hpx, hq, hr, Bool.or_false, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons]; omega
      · exact absurd (hexx hq) (by simp [hr])

theorem filter_length_perm {α} (l₁ l₂ : List α) (h : l₁.Perm l₂) (p : α → Bool) :
    (l₁.filter p).length = (l₂.filter p).length := (h.filter p).length_eq

theorem filter_len_mono {α} (p q : α → Bool) : ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
    (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro h
      have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a <;> simp <;> try omega
      exact absurd (h a (List.mem_cons_self ..) hp) (by simp [hq])

theorem filter_len_strict {α} (p q : α → Bool) : ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
    (∃ a ∈ l, q a = true ∧ p a = false) → (l.filter p).length < (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _ ⟨a, ha, _⟩; simp at ha
  | cons a l ih =>
      intro h ⟨w, hw, hwq, hwp⟩
      have hmono := filter_len_mono p q l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [hwq, hwp]; omega
      · have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) ⟨w, hw, hwq, hwp⟩
        cases hp : p a <;> cases hq : q a <;> simp <;> try omega
        exact absurd (h a (List.mem_cons_self ..) hp) (by simp [hq])

theorem find?_filter_none {α : Type _} (l : List α) (p q : α → Bool) (h : l.find? p = none) :
    (l.filter q).find? p = none := by
  rw [List.find?_eq_none] at h ⊢
  intro x hx
  exact h x (List.mem_filter.mp hx).1

/-! ## Searching, `take` and `drop` -/

theorem getElem?_map_eq {α β} (l : List α) (f : α → β) (i : Nat) :
    (l.map f)[i]? = (l[i]?).map f := List.getElem?_map

theorem takeWhile_mem_true {α} (f : α → Bool) : ∀ (l : List α) (x : α), x ∈ l.takeWhile f → f x = true := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons a l ih =>
      intro x h
      simp only [List.takeWhile_cons] at h
      cases ha : f a
      · simp [ha] at h
      · simp only [ha, ite_true, List.mem_cons] at h
        rcases h with rfl | h
        · exact ha
        · exact ih x h

theorem dropWhile_head_false {α} (f : α → Bool) : ∀ (l : List α) (x : α) (t : List α),
    l.dropWhile f = x :: t → f x = false := by
  intro l
  induction l with
  | nil => intro x t h; simp at h
  | cons a l ih =>
      intro x t h
      simp only [List.dropWhile_cons] at h
      cases ha : f a
      · simp [ha] at h; rw [← h.1]; exact ha
      · simp only [ha, ite_true] at h; exact ih x t h

theorem find?_skip {α} (p : α → Bool) (A B : List α) (m : α) (hm : p m = false) :
    (A ++ m :: B).find? p = (A ++ B).find? p := by
  rw [List.find?_append, List.find?_append, List.find?_cons, hm]

theorem find_drop_eq {α} (p : α → Bool) (M : List α) :
    ∀ (k a : Nat), k = j - a → a ≤ j → (∀ i, a ≤ i → i < j → ∀ z, M[i]? = some z → p z = false) →
      (∀ z, M[j]? = some z → p z = true) → (M.drop a).find? p = M[j]? := by
  intro k
  induction k with
  | zero =>
      intro a hk haj _ hj
      have : a = j := by omega
      subst this
      cases hz : M[a]? with
      | none =>
          rw [List.drop_eq_nil_of_le]
          · rfl
          · rcases Nat.lt_or_ge a M.length with h | h
            · rw [List.getElem?_eq_getElem h] at hz; cases hz
            · exact h
      | some z =>
          have ha : a < M.length := by
            rcases Nat.lt_or_ge a M.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hz; cases hz
          rw [List.drop_eq_getElem_cons ha, List.find?_cons]
          rw [List.getElem?_eq_getElem ha] at hz; cases hz
          rw [hj _ (List.getElem?_eq_getElem ha)]
  | succ k ih =>
      intro a hk haj hreg hj
      rcases Nat.lt_or_ge a M.length with ha | ha
      · rw [List.drop_eq_getElem_cons ha, List.find?_cons,
          hreg a (Nat.le_refl _) (by omega) _ (List.getElem?_eq_getElem ha)]
        exact ih (a + 1) (by omega) (by omega) (fun i h1 h2 z hz => hreg i (by omega) h2 z hz) hj
      · rw [List.drop_eq_nil_of_le ha, List.getElem?_eq_none (by omega)]; rfl

theorem find_drop_eq' {α} (p : α → Bool) (M : List α) (a j : Nat) (haj : a ≤ j)
    (hreg : ∀ i, a ≤ i → i < j → ∀ z, M[i]? = some z → p z = false)
    (hj : ∀ z, M[j]? = some z → p z = true) : (M.drop a).find? p = M[j]? :=
  find_drop_eq (j := j) p M (j - a) a rfl haj hreg hj

/-- The first match of `p` after `a` sits at an index `j ≥ a`, with no match before. -/
theorem find_drop_index {α} (p : α → Bool) (M : List α) (a : Nat) :
    ∃ j, a ≤ j ∧ j ≤ a + (M.drop a).length ∧
      (∀ i, a ≤ i → i < j → ∀ z, M[i]? = some z → p z = false) ∧
      (∀ z, M[j]? = some z → p z = true) ∧ (M.drop a).find? p = M[j]? := by
  cases hf : (M.drop a).find? p with
  | some z =>
      obtain ⟨hz, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hf
      have hj : M[a + as.length]? = some z := by rw [← List.getElem?_drop, hsplit]; simp
      refine ⟨a + as.length, by omega, by rw [hsplit]; simp, ?_, ?_, hj.symm⟩
      · intro i h1 h2 w hw
        have : (M.drop a)[i - a]? = some w := by
          rw [List.getElem?_drop, show a + (i - a) = i by omega]; exact hw
        rw [hsplit, List.getElem?_append_left (by omega)] at this
        have := has w (List.mem_of_getElem? this)
        simpa using this
      · intro w hw; rw [hj] at hw; cases hw; exact hz
  | none =>
      have hn := List.find?_eq_none.mp hf
      refine ⟨a + (M.drop a).length, by omega, Nat.le_refl _, ?_, ?_, ?_⟩
      · intro i h1 _ w hw
        have : (M.drop a)[i - a]? = some w := by
          rw [List.getElem?_drop, show a + (i - a) = i by omega]; exact hw
        have := hn w (List.mem_of_getElem? this)
        simpa using this
      · intro w hw
        rw [List.getElem?_eq_none (by simp; omega)] at hw; cases hw
      · rw [List.getElem?_eq_none (by simp; omega)]

/-! ## Duplicate-free lists and sublists -/

theorem nodup_map_inj {α β} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a rest ih =>
      intro hnd x hx y hy hxy
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd.1
      · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd.1
      · exact ih hnd.2 x hx' y hy' hxy

theorem nodup_of_map {α β} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
      intro h
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      exact ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), ih h.2⟩

theorem sublist_order {α} : ∀ (l₁ l₂ : List α), l₁.Sublist l₂ →
    ∀ (i j : Nat) (a b : α), i < j → l₁[i]? = some a → l₁[j]? = some b →
      ∃ i' j' : Nat, i' < j' ∧ l₂[i']? = some a ∧ l₂[j']? = some b := by
  intro l₁ l₂ h
  induction h with
  | slnil => intro i j a b _ hi; simp at hi
  | cons x _ ih =>
      intro i j a b hij hi hj
      obtain ⟨i1, j1, h1, hi1, hj1⟩ := ih i j a b hij hi hj
      exact ⟨i1 + 1, j1 + 1, by omega, by simpa using hi1, by simpa using hj1⟩
  | @cons_cons l₁ l₂ x hsub ih =>
      intro i j a b hij hi hj
      cases j with
      | zero => omega
      | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          cases i with
          | zero =>
              simp at hi
              obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hsub.mem (List.mem_of_getElem? hj))
              exact ⟨0, k + 1, by omega, by simp [hi], by simpa using hk⟩
          | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              obtain ⟨i1, j1, h1, hi1, hj1⟩ := ih i j a b (by omega) hi hj
              exact ⟨i1 + 1, j1 + 1, by omega, by simpa using hi1, by simpa using hj1⟩

/-! ## `flatMap` -/

theorem flatMap_congr' {α β} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem infix_flatMap {α β} (g : α → List β) (l : List α) (a : α) (ha : a ∈ l) :
    g a <:+: l.flatMap g := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  exact ⟨l1.flatMap g, l2.flatMap g, by simp [List.flatMap_append]⟩

theorem head_flatMap {α β} (g : α → List β) : ∀ (l : List α) (h : β),
    (l.flatMap g).head? = some h → ∃ a ∈ l, (g a).head? = some h := by
  intro l
  induction l with
  | nil => intro h hh; simp at hh
  | cons a l ih =>
      intro h hh
      simp only [List.flatMap_cons] at hh
      cases hg : g a with
      | nil =>
          rw [hg, List.nil_append] at hh
          obtain ⟨b, hb, hb'⟩ := ih h hh
          exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
      | cons x xs =>
          rw [hg] at hh
          exact ⟨a, List.mem_cons_self .., by rw [hg]; simpa using hh⟩

theorem flatMap_eq_flatten_map {α β} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := List.flatMap_def

/-! ## Monadic folds -/

/--
If every successful step preserves a property, a successful
`foldlM` over any finite list preserves that property.

The property is arbitrary, so this applies to replay contexts
as well as other kinds of state.
-/
theorem foldlM_preserves_property
    {α β : Type}
    (events : List β)
    (step : α → β → Option α)
    (property : α → Prop)
    (hstep : ∀ (s t : α) (e : β),
      property s →
      step s e = some t →
      property t)
    (start finish : α)
    (hstart : property start)
    (hrun : events.foldlM step start = some finish) :
    property finish := by
  induction events generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hstart
  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hfirst : step start event with
      | none =>
          simp [hfirst] at hrun
      | some middle =>
          have hmiddle : property middle :=
            hstep start middle event hstart hfirst
          have hrest :
              rest.foldlM step middle = some finish := by
            simpa [hfirst] using hrun
          exact ih middle hmiddle hrest

/--
A successful fold preserves a version-indexed invariant
if every individual transition preserves that invariant
while updating the corresponding version.

Unlike an ordinary fold invariant, the property here
depends on both the current state and current version.
-/
theorem foldlM_tracks_version
    {α β γ : Type}
    (events : List β)
    (step : α → β → Option α)
    (nextVersion : γ → β → γ)
    (property : α → γ → Prop)
    (hstep : ∀ (s t : α) (e : β) (v : γ),
      property s v →
      step s e = some t →
      property t (nextVersion v e))
    (start finish : α)
    (version : γ)
    (hstart : property start version)
    (hrun : events.foldlM step start = some finish) :
    property finish
      (events.foldl nextVersion version) := by
  induction events generalizing start version with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hstart

  | cons event rest ih =>
      simp only [List.foldlM_cons] at hrun

      cases hfirst : step start event with
      | none =>
          simp [hfirst] at hrun

      | some middle =>
          have hmiddle :
              property middle
                (nextVersion version event) :=
            hstep start middle event version
              hstart hfirst

          have hrest :
              rest.foldlM step middle =
                some finish := by
            simpa [hfirst] using hrun

          change property finish
            (rest.foldl nextVersion
              (nextVersion version event))

          exact ih middle
            (nextVersion version event)
            hmiddle hrest

/-! ## Comparisons -/

theorem ite_le_of {c : Prop} [Decidable c] {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) :
    (if c then a else b) ≤ n := by
  split <;> assumption

theorem cmp_of_lt {a b a' b' : Nat} (h : a < b) (h' : a' < b') :
    (a' = b' ↔ a = b) ∧ (a' < b' ↔ a < b) := by
  constructor <;> constructor <;> intro <;> omega

theorem cmp_of_eq {a b a' b' : Nat} (h : a = b) (h' : a' = b') :
    (a' = b' ↔ a = b) ∧ (a' < b' ↔ a < b) := by
  constructor <;> constructor <;> intro <;> omega

theorem cmp_of_gt {a b a' b' : Nat} (h : b < a) (h' : b' < a') :
    (a' = b' ↔ a = b) ∧ (a' < b' ↔ a < b) := by
  constructor <;> constructor <;> intro <;> omega

end EgWalker
