import EgWalker.Proofs.Basic.EventIdLemmas

/-!
# Saturation of the executable causal closure

`causalClosureIds graph F` runs `graph.length` rounds of parent expansion.
This module proves that, when every parent reference names a graph event
(`ValidParents`), the result is *closed under parents*: if a graph event's ID
is in the closure, so are all of its parents. Consequently the closure is
transitive: the closure of a member's parents is contained in it.

Mathematical idea: each non-saturated round adds at least one new *graph*
event ID (every added ID is a parent, hence a graph ID). Counting the graph IDs
already present, that count strictly increases until saturation and never
exceeds `graph.length`. So after `graph.length` rounds, either a fixpoint
was reached earlier (and is preserved), or every graph ID is present, in
which case closure under parents is immediate.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## The closure stays inside the graph

When the starting IDs are graph IDs and the graph is closed under parents
(`GraphClosedIds`), `causalClosureIds` returns only graph IDs
(`causalClosureIds_stays_in`). -/

/-- A graph's event whose ID is scheduled must have the same parents as
    the matching event in the schedule. -/
def GraphClosedIds (graph : EventGraph) (allowed : List EventId) : Prop :=
  ∀ event, event ∈ graph → event.id ∈ allowed →
    ∀ parent, parent ∈ event.parents → parent ∈ allowed

/-- Boolean containment of EventIds implies ordinary list membership.

    This uses a membership witness instead of recursive simplification.
-/
private theorem eventId_mem_of_contains
    (ids : List EventId) (id : EventId)
    (h : ids.contains id = true) : id ∈ ids := by
  obtain ⟨found, hfound, hbeq⟩ :=
    (List.contains_iff_exists_mem_beq).mp h
  have heq : id = found :=
    eventId_beq_implies_eq id found hbeq
  rw [heq]
  exact hfound

/-- Folding fresh parent IDs into an accumulator preserves containment in
    a larger allowed set whenever every parent was already allowed. -/
private theorem insertParentIds_stays_in
    (parents allowed : List EventId) :
    (∀ p, p ∈ parents → p ∈ allowed) →
    ∀ acc : List EventId,
      (∀ id, id ∈ acc → id ∈ allowed) →
      ∀ id,
        id ∈ parents.foldl
          (fun ids p => if ids.contains p then ids else p :: ids) acc →
        id ∈ allowed := by
  induction parents with
  | nil =>
      intro _ acc hacc id hmem
      exact hacc id (by simpa using hmem)
  | cons parent rest ih =>
      intro hparents acc hacc id hmem
      have hparentAllowed : parent ∈ allowed :=
        hparents parent (by simp)
      have hrestAllowed : ∀ p, p ∈ rest → p ∈ allowed := by
        intro p hp
        exact hparents p (by simp [hp])
      have hstep : ∀ x,
          x ∈ (if acc.contains parent then acc else parent :: acc) →
          x ∈ allowed := by
        intro x hx
        cases hc : acc.contains parent with
        | true =>
            exact hacc x (by simpa [hc] using hx)
        | false =>
            have hmemStep : x = parent ∨ x ∈ acc := by
              simpa [hc] using hx
            rcases hmemStep with rfl | hrest
            · exact hparentAllowed
            · exact hacc x hrest
      apply ih hrestAllowed
        (if acc.contains parent then acc else parent :: acc) hstep id
      simpa only [List.foldl_cons] using hmem

/-- The executable single-round parent expansion stays within any
    parent-closed superset of its initial IDs. -/
theorem expandParentsOnce_stays_in
    (graph : EventGraph) (known allowed : List EventId)
    (hclosed : GraphClosedIds graph allowed)
    (hknown : ∀ id, id ∈ known → id ∈ allowed) :
    ∀ id, id ∈ expandParentsOnce graph known → id ∈ allowed := by
  unfold expandParentsOnce
  have hfold : ∀ remaining : EventGraph,
      (∀ event, event ∈ remaining → event ∈ graph) →
      ∀ acc : List EventId,
        (∀ id, id ∈ acc → id ∈ allowed) →
        ∀ id,
          id ∈ remaining.foldl (fun acc event =>
            if known.contains event.id then
              event.parents.foldl
                (fun ids p => if ids.contains p then ids else p :: ids) acc
            else acc) acc →
          id ∈ allowed := by
    intro remaining
    induction remaining with
    | nil =>
        intro _ acc hacc id hmem
        exact hacc id (by simpa using hmem)
    | cons event rest ih =>
        intro hsource acc hacc id hmem
        have hrestSource : ∀ e, e ∈ rest → e ∈ graph := by
          intro e he
          exact hsource e (by simp [he])
        have hnext : ∀ x,
            x ∈ (if known.contains event.id then
              event.parents.foldl
                (fun ids p => if ids.contains p then ids else p :: ids) acc
              else acc) → x ∈ allowed := by
          intro x hx
          cases hc : known.contains event.id with
          | false =>
              exact hacc x (by simpa [hc] using hx)
          | true =>
              have hmemKnown : event.id ∈ known :=
                eventId_mem_of_contains known event.id hc
              have hmemAllowed : event.id ∈ allowed :=
                hknown event.id hmemKnown
              have hparents : ∀ p, p ∈ event.parents → p ∈ allowed :=
                hclosed event (hsource event (by simp)) hmemAllowed
              exact insertParentIds_stays_in event.parents allowed
                hparents acc hacc x (by simpa [hc] using hx)
        exact ih hrestSource _ hnext id
          (by simpa only [List.foldl_cons] using hmem)
  exact hfold graph (by intro event h; exact h) known hknown

/-- Any number of rounds of causal expansion stays in a parent-closed set. -/
theorem causalExpansion_stays_in
    (graph : EventGraph) (allowed frontier : List EventId)
    (hclosed : GraphClosedIds graph allowed)
    (hfrontier : ∀ id, id ∈ frontier → id ∈ allowed)
    (rounds : List Nat) :
    ∀ id,
      id ∈ rounds.foldl
        (fun known _ => expandParentsOnce graph known) frontier →
      id ∈ allowed := by
  induction rounds generalizing frontier with
  | nil =>
      intro id hmem
      exact hfrontier id (by simpa using hmem)
  | cons round rest ih =>
      intro id hmem
      apply ih (expandParentsOnce graph frontier)
        (expandParentsOnce_stays_in graph frontier allowed
          hclosed hfrontier)
      simpa only [List.foldl_cons] using hmem

/-- The actual `causalClosureIds` implementation cannot leave a closed
    superset containing its initial frontier. -/
theorem causalClosureIds_stays_in
    (graph : EventGraph) (allowed frontier : List EventId)
    (hclosed : GraphClosedIds graph allowed)
    (hfrontier : ∀ id, id ∈ frontier → id ∈ allowed) :
    ∀ id, id ∈ causalClosureIds graph frontier → id ∈ allowed := by
  intro id hid
  have hfold :
      id ∈ (List.range graph.length).foldl
        (fun known _ => expandParentsOnce graph known) frontier := by
    exact (normalizeVersion_mem
      ((List.range graph.length).foldl
        (fun known _ => expandParentsOnce graph known) frontier) id).mp
      (by simpa [causalClosureIds] using hid)
  exact causalExpansion_stays_in graph allowed frontier
    hclosed hfrontier (List.range graph.length) id hfold

/-! ## Exact membership of one expansion round -/

private theorem inner_parent_fold_mem (ps acc : List EventId) (x : EventId) :
    x ∈ ps.foldl (fun ids parent =>
        if ids.contains parent then ids else parent :: ids) acc ↔
      x ∈ acc ∨ x ∈ ps := by
  induction ps generalizing acc with
  | nil => simp
  | cons p rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hc : acc.contains p = true
      · simp only [hc, ite_true]
        have hp : p ∈ acc := (eid_contains_iff acc p).mp hc
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with h | h
            · subst h; exact Or.inl hp
            · exact Or.inr h
      · have hc' : acc.contains p = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false]
        constructor
        · rintro (h | h)
          · rcases List.mem_cons.mp h with h | h
            · subst h; exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with h | h
            · subst h; exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr h

private theorem outer_fold_mem (known : List EventId) (events : EventGraph)
    (acc : List EventId) (x : EventId) :
    x ∈ events.foldl (fun acc event =>
        if known.contains event.id then
          event.parents.foldl (fun ids parent =>
            if ids.contains parent then ids else parent :: ids) acc
        else acc) acc ↔
      x ∈ acc ∨ ∃ e ∈ events, e.id ∈ known ∧ x ∈ e.parents := by
  induction events generalizing acc with
  | nil => simp
  | cons e rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hk : known.contains e.id = true
      · simp only [hk, ite_true]
        rw [inner_parent_fold_mem]
        have hk' : e.id ∈ known := (eid_contains_iff known e.id).mp hk
        constructor
        · rintro ((h | h) | ⟨f, hf, hfk, hx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self .., hk', h⟩
          · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hfk, hx⟩
        · rintro (h | ⟨f, hf, hfk, hx⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hf with hf | hf
            · subst hf; exact Or.inl (Or.inr hx)
            · exact Or.inr ⟨f, hf, hfk, hx⟩
      · have hk' : known.contains e.id = false := by simpa using hk
        simp only [hk', Bool.false_eq_true, ite_false]
        constructor
        · rintro (h | ⟨f, hf, hfk, hx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hfk, hx⟩
        · rintro (h | ⟨f, hf, hfk, hx⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hf with hf | hf
            · subst hf
              exact absurd ((eid_contains_iff known f.id).mpr hfk) (by simp [hk'])
            · exact Or.inr ⟨f, hf, hfk, hx⟩

/-- Exact membership characterisation of one executable expansion round. -/
theorem mem_expandParentsOnce (graph : EventGraph) (known : List EventId)
    (x : EventId) :
    x ∈ expandParentsOnce graph known ↔
      x ∈ known ∨ ∃ e ∈ graph, e.id ∈ known ∧ x ∈ e.parents := by
  unfold expandParentsOnce
  exact outer_fold_mem known graph known x

/-! ## Iterated rounds -/

/-- `k` rounds of expansion. -/
def expandRounds (graph : EventGraph) (frontier : List EventId) : Nat → List EventId
  | 0 => frontier
  | k + 1 => expandParentsOnce graph (expandRounds graph frontier k)

theorem range_foldl_eq_expandRounds (graph : EventGraph)
    (frontier : List EventId) (k : Nat) :
    (List.range k).foldl (fun known _ => expandParentsOnce graph known) frontier =
      expandRounds graph frontier k := by
  induction k with
  | zero => simp [expandRounds]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [expandRounds]

theorem mem_causalClosureIds_iff (graph : EventGraph) (frontier : List EventId)
    (x : EventId) :
    x ∈ causalClosureIds graph frontier ↔
      x ∈ expandRounds graph frontier graph.length := by
  unfold causalClosureIds
  rw [normalizeVersion_mem, range_foldl_eq_expandRounds]

theorem expandRounds_mono (graph : EventGraph) (frontier : List EventId)
    (k : Nat) (x : EventId) (h : x ∈ expandRounds graph frontier k) :
    x ∈ expandRounds graph frontier (k + 1) :=
  (mem_expandParentsOnce graph _ x).mpr (Or.inl h)

theorem expandRounds_mono_le (graph : EventGraph) (frontier : List EventId)
    (j k : Nat) (hjk : j ≤ k) (x : EventId)
    (h : x ∈ expandRounds graph frontier j) :
    x ∈ expandRounds graph frontier k := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this; exact h
  | succ k ih =>
      by_cases hj : j ≤ k
      · exact expandRounds_mono graph frontier k x (ih hj)
      · have : j = k + 1 := by omega
        subst this; exact h

/-- A set of IDs is closed under graph parents. -/
def ParentClosedIds (graph : EventGraph) (ids : List EventId) : Prop :=
  ∀ e ∈ graph, e.id ∈ ids → ∀ p ∈ e.parents, p ∈ ids

/-- Number of graph events whose ID lies in `ids`. -/
def graphIdCount (graph : EventGraph) (ids : List EventId) : Nat :=
  (graph.filter (fun e => ids.contains e.id)).length

private theorem filter_length_le_of_imp (l : EventGraph) (p q : Event → Bool)
    (h : ∀ e ∈ l, p e = true → q e = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      by_cases hp : p a = true
      · have hq := h a (List.mem_cons_self ..) hp
        simp [hp, hq]; omega
      · by_cases hq : q a = true
        · simp [hp, hq]; omega
        · simp [hp, hq]; omega

private theorem filter_length_lt_of_imp (l : EventGraph) (p q : Event → Bool)
    (h : ∀ e ∈ l, p e = true → q e = true)
    (a : Event) (ha : a ∈ l) (hpa : p a = false) (hqa : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha
  | cons b rest ih =>
      have hrest : ∀ e ∈ rest, p e = true → q e = true :=
        fun e he => h e (List.mem_cons_of_mem _ he)
      rcases List.mem_cons.mp ha with hab | hrestMem
      · subst hab
        have hle := filter_length_le_of_imp rest p q hrest
        simp [hpa, hqa]; omega
      · have hlt := ih hrest hrestMem
        by_cases hp : p b = true
        · have hq := h b (List.mem_cons_self ..) hp
          simp [hp, hq]; omega
        · by_cases hq : q b = true
          · simp [hp, hq]; omega
          · simp [hp, hq]; omega

private theorem graphIdCount_le (graph : EventGraph) (ids : List EventId) :
    graphIdCount graph ids ≤ graph.length := by
  unfold graphIdCount
  exact List.length_filter_le _ _

/-- If a round is not closed, it gains a new graph ID. -/
private theorem round_progress (graph : EventGraph) (hvp : ValidParents graph)
    (frontier : List EventId) (k : Nat)
    (hnot : ¬ ParentClosedIds graph (expandRounds graph frontier k)) :
    graphIdCount graph (expandRounds graph frontier k) <
      graphIdCount graph (expandRounds graph frontier (k + 1)) := by
  -- extract a violating parent
  have : ∃ e ∈ graph, e.id ∈ expandRounds graph frontier k ∧
      ∃ p ∈ e.parents, p ∉ expandRounds graph frontier k := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro e he hid p hp
    apply Classical.byContradiction
    intro hpn
    exact hno ⟨e, he, hid, p, hp, hpn⟩
  obtain ⟨e, he, hid, p, hp, hpn⟩ := this
  obtain ⟨pe, hpe, hpeid⟩ := hvp e he p hp
  unfold graphIdCount
  apply filter_length_lt_of_imp graph _ _ _ pe hpe
  · cases hc : (expandRounds graph frontier k).contains pe.id with
    | false => rfl
    | true =>
        have := (eid_contains_iff _ _).mp hc
        rw [hpeid] at this
        exact absurd this hpn
  · apply (eid_contains_iff _ _).mpr
    show pe.id ∈ expandParentsOnce graph (expandRounds graph frontier k)
    rw [hpeid]
    exact (mem_expandParentsOnce graph _ p).mpr (Or.inr ⟨e, he, hid, hp⟩)
  · intro x _ hx
    apply (eid_contains_iff _ _).mpr
    exact expandRounds_mono graph frontier k x.id ((eid_contains_iff _ _).mp hx)

/-- A closed round stays the same set in the next round. -/
private theorem closed_round_stable (graph : EventGraph) (frontier : List EventId)
    (k : Nat) (hc : ParentClosedIds graph (expandRounds graph frontier k)) :
    ∀ x, x ∈ expandRounds graph frontier (k + 1) ↔
      x ∈ expandRounds graph frontier k := by
  intro x
  constructor
  · intro h
    rcases (mem_expandParentsOnce graph _ x).mp h with h | ⟨e, he, hid, hx⟩
    · exact h
    · exact hc e he hid x hx
  · exact expandRounds_mono graph frontier k x

private theorem closed_round_closed_later (graph : EventGraph)
    (frontier : List EventId) (k : Nat)
    (hc : ParentClosedIds graph (expandRounds graph frontier k)) :
    ∀ j, ParentClosedIds graph (expandRounds graph frontier (k + j)) := by
  intro j
  induction j with
  | zero => simpa using hc
  | succ j ih =>
      have hst := closed_round_stable graph frontier (k + j) ih
      intro e he hid p hp
      rw [show k + (j + 1) = (k + j) + 1 by omega] at hid ⊢
      exact (hst p).mpr (ih e he ((hst e.id).mp hid) p hp)

/-- After `k` rounds, either the set is closed or at least `k` graph IDs are present. -/
private theorem rounds_closed_or_count (graph : EventGraph) (hvp : ValidParents graph)
    (frontier : List EventId) (k : Nat) :
    ParentClosedIds graph (expandRounds graph frontier k) ∨
      k ≤ graphIdCount graph (expandRounds graph frontier k) := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
      by_cases hc : ParentClosedIds graph (expandRounds graph frontier (k + 1))
      · exact Or.inl hc
      · right
        rcases ih with hk | hk
        · exact absurd (by simpa using closed_round_closed_later graph frontier k hk 1) hc
        · have := round_progress graph hvp frontier k (by
            intro hk'
            exact hc (by simpa using closed_round_closed_later graph frontier k hk' 1))
          omega

private theorem all_graph_ids_closed (graph : EventGraph) (hvp : ValidParents graph)
    (ids : List EventId) (hall : graphIdCount graph ids = graph.length) :
    ParentClosedIds graph ids := by
  -- every graph ID is in `ids`
  have hevery : ∀ e ∈ graph, e.id ∈ ids := by
    intro e he
    apply Classical.byContradiction
    intro hn
    have hlt : graphIdCount graph ids < graph.length := by
      unfold graphIdCount
      have h := filter_length_lt_of_imp graph (fun e => ids.contains e.id)
        (fun _ => true) (by intro _ _ _; rfl) e he
        (by cases hc : ids.contains e.id with
            | false => rfl
            | true => exact absurd ((eid_contains_iff _ _).mp hc) hn) rfl
      have hf : graph.filter (fun _ => true) = graph := List.filter_eq_self.mpr (by intros; rfl)
      rw [hf] at h
      exact h
    omega
  intro e he _ p hp
  obtain ⟨pe, hpe, hpeid⟩ := hvp e he p hp
  rw [← hpeid]
  exact hevery pe hpe

/-- **Closure saturation.** The executable causal closure is parent-closed. -/
theorem causalClosureIds_parent_closed (graph : EventGraph)
    (hvp : ValidParents graph) (frontier : List EventId) :
    ParentClosedIds graph (causalClosureIds graph frontier) := by
  have key : ParentClosedIds graph (expandRounds graph frontier graph.length) := by
    rcases rounds_closed_or_count graph hvp frontier graph.length with h | h
    · exact h
    · exact all_graph_ids_closed graph hvp _
        (Nat.le_antisymm (graphIdCount_le graph _) h)
  intro e he hid p hp
  rw [mem_causalClosureIds_iff] at hid ⊢
  exact key e he hid p hp

/-- The frontier itself belongs to its closure. -/
theorem frontier_mem_causalClosureIds (graph : EventGraph)
    (frontier : List EventId) (x : EventId) (h : x ∈ frontier) :
    x ∈ causalClosureIds graph frontier := by
  rw [mem_causalClosureIds_iff]
  exact expandRounds_mono_le graph frontier 0 graph.length (Nat.zero_le _) x h

/-- **Transitivity.** For a graph event in the closure, the closure of its
    parents is contained in the closure. -/
theorem causalClosureIds_trans (graph : EventGraph) (hvp : ValidParents graph)
    (frontier : List EventId) (e : Event) (he : e ∈ graph)
    (hid : e.id ∈ causalClosureIds graph frontier) :
    ∀ x, x ∈ parentVersionIds graph e → x ∈ causalClosureIds graph frontier := by
  have hclosed := causalClosureIds_parent_closed graph hvp frontier
  intro x hx
  exact causalClosureIds_stays_in graph (causalClosureIds graph frontier)
    e.parents hclosed (hclosed e he hid) x (by simpa [parentVersionIds] using hx)

/-! ## The executable closure is the mathematical one

Its members are exactly the IDs in the version (`inVersion_iff_mem_closure`). -/

theorem inVersion_of_mem_expandRounds (graph : EventGraph) (F : List EventId) :
    ∀ k x, x ∈ expandRounds graph F k → InVersion graph F x := by
  intro k
  induction k with
  | zero => intro x hx; exact Or.inl hx
  | succ k ih =>
      intro x hx
      rcases (mem_expandParentsOnce graph _ x).mp hx with h | ⟨e, he, hid, hpar⟩
      · exact ih x h
      · have hdp : HappensBefore graph x e.id :=
          HappensBefore.direct ⟨e, he, rfl, hpar⟩
        rcases ih e.id hid with hF | ⟨tip, htip, hb⟩
        · exact Or.inr ⟨e.id, hF, hdp⟩
        · exact Or.inr ⟨tip, htip, HappensBefore.trans hdp hb⟩

theorem mem_closure_of_happensBefore (graph : EventGraph) (hvp : ValidParents graph)
    (F : List EventId) :
    ∀ a b, HappensBefore graph a b → b ∈ causalClosureIds graph F →
      a ∈ causalClosureIds graph F := by
  intro a b hab
  induction hab with
  | direct hdp =>
      obtain ⟨ev, hev, hid, hpar⟩ := hdp
      intro hb
      exact causalClosureIds_parent_closed graph hvp F ev hev (hid ▸ hb) _ hpar
  | trans _ _ ih₁ ih₂ =>
      intro hc
      exact ih₁ (ih₂ hc)

theorem inVersion_iff_mem_closure (graph : EventGraph) (hvp : ValidParents graph)
    (F : List EventId) (x : EventId) :
    InVersion graph F x ↔ x ∈ causalClosureIds graph F := by
  constructor
  · rintro (hx | ⟨tip, htip, hb⟩)
    · exact frontier_mem_causalClosureIds graph F x hx
    · exact mem_closure_of_happensBefore graph hvp F x tip hb
        (frontier_mem_causalClosureIds graph F tip htip)
  · intro hx
    rw [mem_causalClosureIds_iff] at hx
    exact inVersion_of_mem_expandRounds graph F _ x hx

end EgWalker
