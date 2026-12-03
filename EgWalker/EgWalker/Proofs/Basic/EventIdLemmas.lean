import EgWalker.Proofs.Basic.ListLemmas
import EgWalker.ReplaySchedule

/-!
# Event-ID equality and membership

`EventId` derives `BEq` and `DecidableEq` separately, so `==` and
`List.contains` on event IDs need their own bridging lemmas
(`eventId_beq_implies_eq`, `eid_beq_iff`, `beq_eq_decide_eid`,
`contains_eq_true_iff`, `mem_of_contains`, …). This module also holds small
list facts stated for lists of event IDs.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Boolean equality `==` on event IDs -/

theorem eventId_beq_implies_eq
    (a b : EventId)
    (h : (a == b) = true) :
    a = b := by
  cases a with
  | mk ar as =>
      cases b with
      | mk br bs =>
          change (ar == br && as == bs) = true at h
          simp at h
          rcases h with ⟨hr, hs⟩
          subst br
          subst bs
          rfl

theorem eid_beq_iff (a b : EventId) : (a == b) = true ↔ a = b := by
  constructor
  · exact eventId_beq_implies_eq a b
  · intro h
    subst h
    cases a with
    | mk r s =>
        change (r == r && s == s) = true
        simp

theorem beq_eq_decide_eid (a b : EventId) : (a == b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [eid_beq_iff]; simp

theorem bne_eid_iff (a b : EventId) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  cases h : (a == b)
  · simp only [Bool.not_false, true_iff]; intro he; rw [(eid_beq_iff a b).mpr he] at h; cases h
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    exact fun hne => hne ((eid_beq_iff a b).mp h)

theorem opt_eid_beq_iff (a b : Option EventId) : (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b <;> simp
  | some x =>
      cases b with
      | none => simp
      | some y =>
          show (x == y) = true ↔ some x = some y
          rw [eid_beq_iff]; simp

/-! ## `contains` and membership -/

theorem insertion_contains_iff_mem
    (ids : List EventId) (id : EventId) :
    ids.contains id = true ↔ id ∈ ids := by
  constructor
  · intro h
    obtain ⟨found, hfound, hbeq⟩ :=
      (List.contains_iff_exists_mem_beq).mp h
    have heq : id = found :=
      eventId_beq_implies_eq id found hbeq
    rw [heq]
    exact hfound
  · intro h
    apply (List.contains_iff_exists_mem_beq).mpr
    refine ⟨id, h, ?_⟩
    cases id with
    | mk replica seq =>
        change (replica == replica && seq == seq) = true
        simp

theorem eid_contains_iff (ids : List EventId) (id : EventId) :
    ids.contains id = true ↔ id ∈ ids :=
  insertion_contains_iff_mem ids id

theorem contains_eq_true_iff (l : List EventId) (y : EventId) :
    l.contains y = true ↔ y ∈ l :=
  insertion_contains_iff_mem l y

theorem contains_eq_false_iff (l : List EventId) (y : EventId) :
    l.contains y = false ↔ y ∉ l := by
  rw [← contains_eq_true_iff]; simp

theorem mem_of_contains {l : List EventId} {x : EventId} (h : l.contains x = true) : x ∈ l :=
  (contains_eq_true_iff _ _).mp h

theorem contains_of_mem {l : List EventId} {x : EventId} (h : x ∈ l) : l.contains x = true :=
  (contains_eq_true_iff _ _).mpr h

theorem contains_filter (l : List EventId) (f : EventId → Bool) (z : EventId) :
    (l.filter f).contains z = (l.contains z && f z) := by
  apply Bool.eq_iff_iff.mpr
  rw [contains_eq_true_iff, List.mem_filter, Bool.and_eq_true, contains_eq_true_iff]

theorem contains_cons_eid (a : EventId) (l : List EventId) (z : EventId) :
    (a :: l).contains z = (decide (z = a) || l.contains z) := by
  apply Bool.eq_iff_iff.mpr
  rw [contains_eq_true_iff, List.mem_cons, Bool.or_eq_true, contains_eq_true_iff]
  simp

/-- Prepending a different ID does not change membership. -/
theorem insertion_contains_cons_of_ne
    (version : List EventId)
    (newId otherId : EventId)
    (hne : otherId ≠ newId) :
    (newId :: version).contains otherId =
      version.contains otherId := by
  cases hold : version.contains otherId with
  | true =>
      have hmem : otherId ∈ version :=
        (insertion_contains_iff_mem version otherId).mp hold
      have hcons : otherId ∈ newId :: version :=
        List.mem_cons.mpr (Or.inr hmem)
      have htrue :=
        (insertion_contains_iff_mem
          (newId :: version) otherId).mpr hcons
      simp [hold]
  | false =>
      cases hnew : (newId :: version).contains otherId with
      | false =>
          rfl
      | true =>
          have hmem : otherId ∈ newId :: version :=
            (insertion_contains_iff_mem
              (newId :: version) otherId).mp hnew
          rcases List.mem_cons.mp hmem with heq | htail
          · exact False.elim (hne heq)
          · have htrue :=
              (insertion_contains_iff_mem
                version otherId).mpr htail
            rw [hold] at htrue
            cases htrue

theorem filter_cons_keep (base : List EventId) (x : EventId) (l : List EventId)
    (hx : x ∉ base) :
    (x :: l).filter (fun y => !base.contains y) = x :: l.filter (fun y => !base.contains y) := by
  have : base.contains x = false := by
    cases h : base.contains x
    · rfl
    · exact absurd (mem_of_contains h) hx
  simp [this]

/-! ## Lists of event IDs -/

theorem nodup_getElem?_inj (L : List EventId) (hnd : L.Nodup) :
    ∀ (i j : Nat) (a : EventId), L[i]? = some a → L[j]? = some a → i = j := by
  induction L with
  | nil => intro i j a h; simp at h
  | cons x rest ih =>
      intro i j a hi hj
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              simp at hi hj
              subst hi
              exact absurd (List.mem_of_getElem? hj) hnd.1
      | succ i =>
          cases j with
          | zero =>
              simp at hi hj
              subst hj
              exact absurd (List.mem_of_getElem? hi) hnd.1
          | succ j =>
              simp only [List.getElem?_cons_succ] at hi hj
              rw [ih hnd.2 i j a hi hj]

theorem nodup_infix {l L : List EventId} (h : l <:+: L) (hn : L.Nodup) : l.Nodup :=
  hn.sublist h.sublist

theorem disj_app {l1 l2 : List EventId} (h : (l1 ++ l2).Nodup) :
    ∀ x, x ∈ l1 → x ∈ l2 → False :=
  fun x h1 h2 => (List.nodup_append.mp h).2.2 x h1 x h2 rfl

theorem head_append_cases (A B : List EventId) (z : EventId) (h : (A ++ B).head? = some z) :
    A.head? = some z ∨ (A = [] ∧ B.head? = some z) := by
  cases A with
  | nil => exact Or.inr ⟨rfl, by simpa using h⟩
  | cons a A => left; simpa using h

theorem perm_eq_of_ids {α} (l₁ l₂ : List (EventId × α)) (hp : l₁.Perm l₂)
    (hnd : (l₁.map Prod.fst).Nodup) (hid : l₁.map Prod.fst = l₂.map Prod.fst) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.nil_eq hp)
  | cons a r ih =>
      cases l₂ with
      | nil => exact absurd hp.length_eq (by simp)
      | cons b r' =>
          simp only [List.map_cons, List.cons.injEq] at hid
          rw [List.map_cons, List.nodup_cons] at hnd
          have hnd₂ : ((b :: r').map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp
            (by rw [List.map_cons, List.nodup_cons]; exact hnd)
          have hab : a = b := by
            have ha := hp.mem_iff.mp (List.mem_cons_self ..)
            rcases List.mem_cons.mp ha with h | h
            · exact h
            · exfalso
              rw [List.map_cons, List.nodup_cons] at hnd₂
              exact hnd₂.1 (hid.1 ▸ List.mem_map.mpr ⟨a, h, rfl⟩)
          subst hab
          rw [ih r' (List.Perm.cons_inv hp) hnd.2 hid.2]

theorem infix_fm_left {β} (g : EventId → List β) (l1 l2 : List EventId) (mid : List β)
    (a : EventId) (ha : a ∈ l1) : g a <:+: l1.flatMap g ++ mid ++ l2.flatMap g := by
  obtain ⟨s, t, hst⟩ := infix_flatMap g l1 a ha
  exact ⟨s, t ++ mid ++ l2.flatMap g, by rw [← hst]; simp⟩

theorem infix_fm_right {β} (g : EventId → List β) (l1 l2 : List EventId) (mid : List β)
    (a : EventId) (ha : a ∈ l2) : g a <:+: l1.flatMap g ++ mid ++ l2.flatMap g := by
  obtain ⟨s, t, hst⟩ := infix_flatMap g l2 a ha
  exact ⟨l1.flatMap g ++ mid ++ s, t, by rw [← hst]; simp⟩

theorem seg_of_flatten (L U V : List EventId) (bs : List (List EventId)) (blk : List EventId)
    (hL : L = U ++ bs.flatten ++ V) (hb : blk ∈ bs) :
    ∃ X Y, L = X ++ blk ++ Y ∧ U.length ≤ X.length ∧
      X.length + blk.length ≤ U.length + bs.flatten.length := by
  obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hb
  refine ⟨U ++ b1.flatten, b2.flatten ++ V, by rw [hL]; simp, by simp, by simp; omega⟩

theorem lookup_append_some (l₁ l₂ : List (EventId × List EventId)) (k : EventId) (v : List EventId)
    (h : l₁.lookup k = some v) : (l₁ ++ l₂).lookup k = some v := by
  induction l₁ with
  | nil => simp at h
  | cons a l ih =>
      obtain ⟨k', v'⟩ := a
      simp only [List.cons_append, List.lookup] at h ⊢
      cases hb : (k == k')
      · rw [hb] at h; simp only at h ⊢; exact ih h
      · rw [hb] at h; simp only at h ⊢; exact h

theorem lookup_none_of_not_mem (l : List (EventId × List EventId)) (k : EventId)
    (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      obtain ⟨k', v'⟩ := a
      simp only [List.lookup]
      cases hb : (k == k')
      · simp only; exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
      · exact absurd (List.mem_cons.mpr (Or.inl ((eid_beq_iff _ _).mp hb))) h

/-! ## The executable ID order `eventIdLess` -/

theorem eventIdLess_iff (a b : EventId) :
    eventIdLess a b = true ↔
      a.replica < b.replica ∨ (a.replica = b.replica ∧ a.seq < b.seq) := by
  unfold eventIdLess
  by_cases h : a.replica = b.replica
  · simp [h]
  · have : (a.replica == b.replica) = false := by simp [h]
    simp [this, h]

theorem eventIdLess_asymm (a b : EventId) (h : eventIdLess a b = true) :
    eventIdLess b a = false := by
  cases h' : eventIdLess b a
  · rfl
  · rw [eventIdLess_iff] at h h'; omega

/-! ## Lists with the same members (`VerEq`) -/

/-- Versions with the same membership. -/
def VerEq (V₁ V₂ : List EventId) : Prop := ∀ y, V₁.contains y = V₂.contains y

end EgWalker
