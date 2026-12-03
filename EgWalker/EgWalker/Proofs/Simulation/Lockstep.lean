/-!
# Lockstep simulation of partial folds

A small, generic simulation framework. It knows nothing about Eg-walker.

Every optimized replay in this development has the same shape as the basic
replay: a fold of a partial step function (`Option`-valued) over the
topological schedule. Some optimizations change the step at certain schedule
positions (clearing at critical versions), so the step may depend on the
position. `ifold step i xs s` folds `step i`, `step (i+1)`, … over `xs`,
starting at position `i`; the plain monadic fold `List.foldlM` is the
position-independent special case (`ifold_const`).

Two folds over the same list are compared through an invariant
`Inv : Nat → β → γ → Prop` indexed by the schedule position.

* **`lockstep`**: if, whenever `Inv i b c` holds, the two steps at position
  `i` either both fail or both succeed with `Inv (i+1)`-related results, then
  the two whole folds either both fail or both succeed with related results.
  "Both fail, or both succeed with related results" is `Option.Rel` (Lean
  core); `optRel_of_forward_backward` builds it from a forward step and a
  backward success transfer.
* **`forward`**: the forward-only version (every successful run of the first
  fold is matched by a run of the second).
* **`ifold_invariant`**: a one-sided invariant of a single fold.

The induction over the list is done here once; the simulations in
`Proofs/Tombstone/` and `Proofs/Clearing/` only prove one step.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Position-indexed folds -/

/-- Fold a position-dependent partial step over a list, starting at position `i`. -/
def ifold {α σ : Type _} (step : Nat → σ → α → Option σ) : Nat → List α → σ → Option σ
  | _, [], s => some s
  | i, a :: as, s => (step i s a).bind (ifold step (i + 1) as)

section
variable {α σ : Type _}

@[simp] theorem ifold_nil (step : Nat → σ → α → Option σ) (i : Nat) (s : σ) :
    ifold step i [] s = some s := rfl

theorem ifold_cons (step : Nat → σ → α → Option σ) (i : Nat) (a : α) (as : List α) (s : σ) :
    ifold step i (a :: as) s = (step i s a).bind (ifold step (i + 1) as) := rfl

/-- A plain monadic fold is the position-independent special case. -/
theorem ifold_const (f : σ → α → Option σ) :
    ∀ (i : Nat) (xs : List α) (s : σ), ifold (fun _ => f) i xs s = xs.foldlM f s
  | _, [], _ => rfl
  | i, a :: as, s => by
      rw [ifold_cons, List.foldlM_cons]
      cases f s a with
      | none => rfl
      | some s' => exact ifold_const f (i + 1) as s'

/-- Splitting a list after its first element, as seen from a position in it. -/
theorem drop_eq_cons {xs : List α} {i : Nat} {a : α} {rest : List α} (h : xs.drop i = a :: rest) :
    xs[i]? = some a ∧ xs.drop (i + 1) = rest := by
  constructor
  · have : (xs.drop i)[0]? = some a := by rw [h]; rfl
    rw [List.getElem?_drop] at this; simpa using this
  · rw [← List.drop_drop, h]; rfl

theorem drop_eq_cons_of_getElem? {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) :
    xs.drop i = a :: xs.drop (i + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.drop_eq_getElem_cons hlt

end

/-! ## `Option.Rel`: both fail, or both succeed with related results -/

section
variable {β γ δ : Type _}

theorem optRel_of_forward_backward {R : β → γ → Prop} {x : Option β} {y : Option γ}
    (hf : ∀ b, x = some b → ∃ c, y = some c ∧ R b c) (hb : ∀ c, y = some c → ∃ b, x = some b) :
    Option.Rel R x y := by
  cases x with
  | some b => obtain ⟨c, rfl, h⟩ := hf b rfl; exact .some h
  | none =>
      cases y with
      | none => exact .none
      | some c => obtain ⟨b, hb⟩ := hb c rfl; cases hb

theorem optRel_map_eq {R : β → γ → Prop} {x : Option β} {y : Option γ} (h : Option.Rel R x y)
    (f : β → δ) (g : γ → δ) (hfg : ∀ b c, R b c → f b = g c) : x.map f = y.map g := by
  cases h with
  | some h => exact congrArg some (hfg _ _ h)
  | none => rfl

theorem optRel_none_iff {R : β → γ → Prop} {x : Option β} {y : Option γ} (h : Option.Rel R x y) :
    x = none ↔ y = none := by
  cases h <;> simp

theorem optRel_some {R : β → γ → Prop} {x : Option β} {y : Option γ} (h : Option.Rel R x y)
    {b : β} (hx : x = some b) : ∃ c, y = some c ∧ R b c := by
  subst hx; cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem optRel_mono {R S : β → γ → Prop} (hRS : ∀ b c, R b c → S b c) {x : Option β} {y : Option γ}
    (h : Option.Rel R x y) : Option.Rel S x y := by
  cases h with
  | some h => exact .some (hRS _ _ h)
  | none => exact .none

end

/-! ## The simulation theorems -/

section
variable {α β γ : Type _}

/-- **Lockstep simulation.** If one step of the two systems preserves `Inv`
    in the sense of `Option.Rel`, then so does the whole fold over any suffix
    `xs.drop i` of the schedule `xs`. -/
theorem lockstep (xs : List α) (stepB : Nat → β → α → Option β) (stepC : Nat → γ → α → Option γ)
    (Inv : Nat → β → γ → Prop)
    (hstep : ∀ i a b c, xs[i]? = some a → Inv i b c →
      Option.Rel (Inv (i + 1)) (stepB i b a) (stepC i c a)) :
    ∀ (post : List α) (i : Nat) (b : β) (c : γ), xs.drop i = post → Inv i b c →
      Option.Rel (Inv (i + post.length)) (ifold stepB i post b) (ifold stepC i post c)
  | [], i, b, c, _, h => .some h
  | a :: rest, i, b, c, hd, h => by
      obtain ⟨ha, hd'⟩ := drop_eq_cons hd
      rw [ifold_cons, ifold_cons]
      have H := hstep i a b c ha h
      generalize stepB i b a = x at H ⊢
      generalize stepC i c a = y at H ⊢
      cases H with
      | none => exact .none
      | some h1 =>
          have := lockstep xs stepB stepC Inv hstep rest (i + 1) _ _ hd' h1
          rw [show i + 1 + rest.length = i + (a :: rest).length by simp; omega] at this
          exact this

/-- **Forward simulation.** Every successful run of the first fold is matched by
    a successful run of the second, with related results. -/
theorem forward (xs : List α) (stepB : Nat → β → α → Option β) (stepC : Nat → γ → α → Option γ)
    (Inv : Nat → β → γ → Prop)
    (hstep : ∀ i a b b' c, xs[i]? = some a → Inv i b c → stepB i b a = some b' →
      ∃ c', stepC i c a = some c' ∧ Inv (i + 1) b' c') :
    ∀ (post : List α) (i : Nat) (b : β) (c : γ), xs.drop i = post → Inv i b c →
      ∀ b', ifold stepB i post b = some b' →
        ∃ c', ifold stepC i post c = some c' ∧ Inv (i + post.length) b' c'
  | [], i, b, c, _, h, b', hb' => by
      cases hb'; exact ⟨c, rfl, h⟩
  | a :: rest, i, b, c, hd, h, b', hb' => by
      obtain ⟨ha, hd'⟩ := drop_eq_cons hd
      rw [ifold_cons] at hb'
      cases hb1 : stepB i b a with
      | none => rw [hb1] at hb'; cases hb'
      | some b1 =>
          rw [hb1, Option.bind_some] at hb'
          obtain ⟨c1, hc1, h1⟩ := hstep i a b b1 c ha h hb1
          obtain ⟨c', hc', h'⟩ := forward xs stepB stepC Inv hstep rest (i + 1) b1 c1 hd' h1 b' hb'
          refine ⟨c', by rw [ifold_cons, hc1, Option.bind_some]; exact hc', ?_⟩
          rw [show i + (a :: rest).length = i + 1 + rest.length by simp; omega]
          exact h'

/-- **Invariant of a single fold.** -/
theorem ifold_invariant (xs : List α) (step : Nat → β → α → Option β) (P : Nat → β → Prop)
    (hstep : ∀ i a b b', xs[i]? = some a → P i b → step i b a = some b' → P (i + 1) b') :
    ∀ (post : List α) (i : Nat) (b : β), xs.drop i = post → P i b →
      ∀ b', ifold step i post b = some b' → P (i + post.length) b' := by
  intro post i b hd h b' hb'
  obtain ⟨_, _, h'⟩ := forward xs step (fun _ (_ : Unit) _ => some ()) (fun i b _ => P i b)
    (fun i a b b' _ ha hb hs => ⟨(), rfl, hstep i a b b' ha hb hs⟩) post i b () hd h b' hb'
  exact h'

end

end EgWalker
