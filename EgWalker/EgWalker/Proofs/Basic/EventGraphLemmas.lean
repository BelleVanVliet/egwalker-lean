import EgWalker.Proofs.Basic.EventIdLemmas

/-!
# Basic event-graph facts

Facts that depend only on the event-graph model (`EventGraph`,
`UniqueIds`, `HappensBefore`): events are determined by their IDs when IDs are
unique, causality is monotone in the graph and ends at a parent of its target,
and index-based and split-based formulations of "parents come first" agree.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Events are determined by their IDs -/

/-- With unique IDs, two graph events carrying the same ID are identical. -/
theorem graph_event_eq_of_id
    (graph : EventGraph) (hunique : UniqueIds graph)
    (a b : Event) (ha : a ∈ graph) (hb : b ∈ graph)
    (hid : a.id = b.id) : a = b := by
  induction graph generalizing a b with
  | nil =>
      cases ha
  | cons head tail ih =>
      have huniqueCons :
          (head.id :: tail.map Event.id).Nodup := hunique
      have hnot : head.id ∉ tail.map Event.id :=
        (List.nodup_cons.mp huniqueCons).1
      have htailUnique : UniqueIds tail :=
        (List.nodup_cons.mp huniqueCons).2
      rcases List.mem_cons.mp ha with haHead | haTail
      · subst a
        rcases List.mem_cons.mp hb with hbHead | hbTail
        · subst b
          rfl
        · have hbid : b.id ∈ tail.map Event.id :=
            List.mem_map.mpr ⟨b, hbTail, rfl⟩
          have hheadid : head.id ∈ tail.map Event.id := by
            simpa [hid] using hbid
          exact False.elim (hnot hheadid)
      · rcases List.mem_cons.mp hb with hbHead | hbTail
        · subst b
          have haid : a.id ∈ tail.map Event.id :=
            List.mem_map.mpr ⟨a, haTail, rfl⟩
          have hheadid : head.id ∈ tail.map Event.id := by
            simpa [hid] using haid
          exact False.elim (hnot hheadid)
        · exact ih htailUnique a b haTail hbTail hid

theorem event_eq_of_id_in (applied : EventGraph) (hu : (applied.map Event.id).Nodup)
    (a b : Event) (ha : a ∈ applied) (hb : b ∈ applied) (h : a.id = b.id) : a = b :=
  graph_event_eq_of_id applied hu a b ha hb h

theorem ids_contains_iff (L : EventGraph) (y : EventId) :
    (L.map Event.id).contains y = true ↔ ∃ e ∈ L, e.id = y := by
  rw [contains_eq_true_iff, List.mem_map]

theorem nodup_ids_disjoint (a₁ a₂ : EventGraph) (d : Event)
    (h : ((a₁ ++ d :: a₂).map Event.id).Nodup) (x : EventId)
    (h₁ : x ∈ a₁.map Event.id) (h₂ : x ∈ a₂.map Event.id) : False := by
  induction a₁ with
  | nil => cases h₁
  | cons b rest ih =>
      rw [List.cons_append, List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp h₁ with hx | hx
      · subst hx
        apply h.1
        rw [List.map_append, List.map_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ h₂)
      · exact ih h.2 hx

theorem nodup_split_unique (l a a' b b' : EventGraph) (e : Event) (hnd : (l.map Event.id).Nodup)
    (h₁ : l = a ++ e :: b) (h₂ : l = a' ++ e :: b') : a = a' := by
  subst h₁
  induction a generalizing a' with
  | nil =>
      cases a' with
      | nil => rfl
      | cons y r =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₂
          obtain ⟨rfl, hb⟩ := h₂
          simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnd
          exact absurd (by rw [hb]; simp) hnd.1
  | cons x r ih =>
      cases a' with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₂
          obtain ⟨rfl, _⟩ := h₂
          simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
          exact absurd (by simp) hnd.1
      | cons y r' =>
          simp only [List.cons_append, List.cons.injEq] at h₂
          obtain ⟨rfl, h₂⟩ := h₂
          rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
          rw [ih r' hnd.2 h₂]

/-- In a filtered list, an element of the prefix occurs before a later
    element in the original list. -/
theorem filter_split_order (p : Event → Bool) :
    ∀ (l pre post : EventGraph) (d e : Event),
      l.filter p = pre ++ e :: post → d ∈ pre →
      ∃ a₁ a₂, l = a₁ ++ d :: a₂ ∧ e ∈ a₂ := by
  intro l
  induction l with
  | nil =>
      intro pre post d e h hd
      cases pre <;> simp at h
  | cons h t ih =>
      intro pre post d e hf hd
      by_cases hp : p h = true
      · rw [List.filter_cons, ite_eq_left hp] at hf
        cases pre with
        | nil => cases hd
        | cons h' pre' =>
            simp only [List.cons_append, List.cons.injEq] at hf
            obtain ⟨hh, ht⟩ := hf
            rcases List.mem_cons.mp hd with hdh | hdpre
            · refine ⟨[], t, by rw [hdh, hh]; rfl, ?_⟩
              have : e ∈ t.filter p := by rw [ht]; simp
              exact (List.mem_filter.mp this).1
            · obtain ⟨a₁, a₂, ht', he⟩ := ih pre' post d e ht hdpre
              exact ⟨h :: a₁, a₂, by rw [ht']; rfl, he⟩
      · rw [List.filter_cons, ite_eq_right hp] at hf
        obtain ⟨a₁, a₂, ht', he⟩ := ih pre post d e hf hd
        exact ⟨h :: a₁, a₂, by rw [ht']; rfl, he⟩

/-! ## Causality (`HappensBefore`) -/

theorem happensBefore_mono (H graph : EventGraph) (hsub : ∀ x ∈ H, x ∈ graph) :
    ∀ a b, HappensBefore H a b → HappensBefore graph a b := by
  intro a b h
  induction h with
  | direct hdp =>
      obtain ⟨ev, hev, hid, hpar⟩ := hdp
      exact HappensBefore.direct ⟨ev, hsub ev hev, hid, hpar⟩
  | trans _ _ ih₁ ih₂ => exact HappensBefore.trans ih₁ ih₂

/-- Last step of a causal chain: the target event exists in the graph. -/
theorem hb_target (G : EventGraph) : ∀ x y, HappensBefore G x y → ∃ ey ∈ G, ey.id = y := by
  intro x y h
  induction h with
  | direct hd => obtain ⟨e, he, hid, _⟩ := hd; exact ⟨e, he, hid⟩
  | trans _ _ _ ih₂ => exact ih₂

theorem hb_last (G : EventGraph) (hu : UniqueIds G) (a : Event) (ha : a ∈ G) :
    ∀ x y, HappensBefore G x y → y = a.id →
      x ∈ a.parents ∨ ∃ tip ∈ a.parents, HappensBefore G x tip := by
  intro x y h
  induction h with
  | direct hd =>
      rename_i p c
      intro hc
      obtain ⟨e, he, heid, hpe⟩ := hd
      have : e = a := graph_event_eq_of_id G hu e a he ha (heid.trans hc)
      subst this
      exact Or.inl hpe
  | trans h₁ h₂ ih₁ ih₂ =>
      rename_i p q r
      intro hr
      rcases ih₂ hr with hq | ⟨tip, htip, hqt⟩
      · exact Or.inr ⟨q, hq, h₁⟩
      · exact Or.inr ⟨tip, htip, HappensBefore.trans h₁ hqt⟩

/-- If every parent has a smaller sequence number, causality increases it. -/
theorem happensBefore_seq_lt (G : EventGraph)
    (hrank : ∀ e ∈ G, ∀ p ∈ e.parents, p.seq < e.id.seq) :
    ∀ a b, HappensBefore G a b → a.seq < b.seq := by
  intro a b h
  induction h with
  | direct hdp =>
      obtain ⟨ev, hev, hid, hp⟩ := hdp
      rw [← hid]; exact hrank ev hev _ hp
  | trans _ _ ih₁ ih₂ => omega

/-! ## Parents-first orders -/

/-- If fewer than graph.length entries have been visited, at least one
    graph event has an ID not present in the visited history. -/
theorem structural_unprocessed_event_exists
    (graph done : EventGraph)
    (hunique : UniqueIds graph)
    (hshort : done.length < graph.length) :
    ∃ event, event ∈ graph ∧ event.id ∉ done.map Event.id := by
  classical
  by_cases hfound :
      ∃ event, event ∈ graph ∧ event.id ∉ done.map Event.id
  · exact hfound
  · have hsubset : (graph.map Event.id) ⊆ (done.map Event.id) := by
      intro id hid
      by_cases hmember : id ∈ done.map Event.id
      · exact hmember
      · obtain ⟨event, hmem, heq⟩ := List.mem_map.mp hid
        have hmissing : event.id ∉ done.map Event.id := by
          simpa [heq] using hmember
        exact False.elim (hfound ⟨event, hmem, hmissing⟩)
    have hlength : graph.length ≤ done.length := by
      have hle := List.Nodup.length_le_of_subset hunique hsubset
      simpa only [List.length_map] using hle
    omega

theorem topo_index_of_parents (s : EventGraph)
    (h : ∀ a e b, s = a ++ e :: b → ∀ p ∈ e.parents, ∃ x ∈ a, x.id = p) :
    ∀ n e, s[n]? = some e → ∀ p ∈ e.parents, ∃ y ∈ s.take n, y.id = p := by
  intro n e hn p hp
  have hlt : n < s.length := by
    rcases Nat.lt_or_ge n s.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hn; cases hn
  have hs : s = s.take n ++ e :: s.drop (n + 1) := by
    have h1 := List.take_append_drop n s
    rw [List.drop_eq_getElem_cons hlt] at h1
    rw [List.getElem?_eq_getElem hlt] at hn
    cases hn
    exact h1.symm
  exact h _ e _ hs p hp

theorem topo_parents_of_index (s : EventGraph)
    (h : ∀ n e, s[n]? = some e → ∀ p ∈ e.parents, ∃ y ∈ s.take n, y.id = p) :
    ∀ a e b, s = a ++ e :: b → ∀ p ∈ e.parents, ∃ x ∈ a, x.id = p := by
  intro a e b hs p hp
  have hidx : s[a.length]? = some e := by rw [hs]; simp
  have htake : s.take a.length = a := by rw [hs]; simp
  rw [← htake]
  exact h a.length e hidx p hp

/-! ## Causality and versions in a larger graph -/

theorem inVersion_down (graph : EventGraph) (F : List EventId) (a b : EventId)
    (hab : HappensBefore graph a b) (hb : InVersion graph F b) : InVersion graph F a := by
  rcases hb with hF | ⟨tip, htip, hbt⟩
  · exact Or.inr ⟨b, hF, hab⟩
  · exact Or.inr ⟨tip, htip, HappensBefore.trans hab hbt⟩

/-- Causal chains below a version stay inside any subgraph that contains
    the version's events. -/
theorem happensBefore_transfer (graph H : EventGraph) (F : List EventId)
    (hcontains : ∀ ev ∈ graph, InVersion graph F ev.id → ev ∈ H) :
    ∀ a b, HappensBefore graph a b → InVersion graph F b → HappensBefore H a b := by
  intro a b h
  induction h with
  | direct hdp =>
      obtain ⟨ev, hev, hid, hpar⟩ := hdp
      intro hb
      exact HappensBefore.direct ⟨ev, hcontains ev hev (hid ▸ hb), hid, hpar⟩
  | @trans a b c hab hbc ih₁ ih₂ =>
      intro hc
      exact HappensBefore.trans (ih₁ (inVersion_down graph F b c hbc hc)) (ih₂ hc)

end EgWalker
