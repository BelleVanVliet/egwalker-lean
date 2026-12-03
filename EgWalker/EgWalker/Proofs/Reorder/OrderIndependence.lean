import EgWalker.Proofs.Reorder.SwapCommute

/-!
# Schedule independence, part 4: order independence without concurrent insertions

If no two insertions of `G` are concurrent, then replaying any two
topological orders of the same events (after a common prefix) yields
equivalent contexts. Proof: bubble the first event of one order to the front
of the other by adjacent swaps (`swap_adjacent`); every event it passes is
concurrent with it, so the two are not both insertions.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- No two distinct insertions of `G` are causally concurrent. -/
def NoConcurrentInsertions (G : EventGraph) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, a.id ≠ b.id →
    (∃ i v, a.op = .insert i v) → (∃ i v, b.op = .insert i v) →
    HappensBefore G a.id b.id ∨ HappensBefore G b.id a.id

theorem ctxEquiv_trans {c₁ c₂ c₃ : ReplayContext} (h₁ : CtxEquiv c₁ c₂) (h₂ : CtxEquiv c₂ c₃) :
    CtxEquiv c₁ c₃ :=
  ⟨h₁.items.trans h₂.items, fun r => (h₁.dels r).trans (h₂.dels r),
   fun x => (h₁.applied x).trans (h₂.applied x)⟩

theorem ctxEquiv_refl (c : ReplayContext) : CtxEquiv c c :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A causal predecessor lies in the executable parent version of its successor. -/
theorem happensBefore_mem_parentVersion (G : EventGraph) (hvalid : StructurallyValid G) :
    ∀ a b, HappensBefore G a b → ∀ ev ∈ G, ev.id = b → a ∈ parentVersionIds G ev := by
  intro a b h
  have key : ∀ ev ∈ G, ev.id = b → InVersion G ev.parents a := by
    induction h with
    | direct hdp =>
        obtain ⟨e', he', he'id, hpar⟩ := hdp
        intro ev hev hevid
        have : e' = ev := graph_event_eq_of_id G hvalid.1 e' ev he' hev (he'id.trans hevid.symm)
        subst this
        exact Or.inl hpar
    | @trans a b c hab _ _ ih₂ =>
        intro ev hev hevid
        exact inVersion_down G ev.parents a b hab (ih₂ ev hev hevid)
  intro ev hev hevid
  unfold parentVersionIds
  exact (inVersion_iff_mem_closure G hvalid.2.1 ev.parents a).mp (key ev hev hevid)

/-- Events at positions `… z … x …` of a topological order, with `x`'s parents
    all before `z`, are concurrent, so they are not both insertions. -/
theorem not_both_insertions (G : EventGraph) (hvalid : StructurallyValid G)
    (hnci : NoConcurrentInsertions G) (s pre u w : EventGraph) (z x : Event)
    (ht : TopoOrder G s) (hs : s = pre ++ u ++ z :: x :: w)
    (hpre : ∀ y ∈ parentVersionIds G x, y ∈ pre.map Event.id) :
    ¬ ((∃ i v, z.op = .insert i v) ∧ (∃ i v, x.op = .insert i v)) := by
  rintro ⟨hz, hx⟩
  have hzG := ht.sub z (by rw [hs]; simp)
  have hxG := ht.sub x (by rw [hs]; simp)
  have hnd := ht.nodup
  rw [hs] at hnd
  simp only [List.map_append, List.map_cons, List.append_assoc] at hnd
  have hne : z.id ≠ x.id := by
    intro heq
    have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1
    rw [List.nodup_cons] at h1
    exact h1.1 (heq ▸ List.mem_cons_self ..)
  rcases hnci z hzG x hxG hne hz hx with h | h
  · -- z precedes x causally: z is in x's parent version, hence in `pre`
    have hzpv := happensBefore_mem_parentVersion G hvalid z.id x.id h x hxG rfl
    have hzpre := hpre z.id hzpv
    exact (List.nodup_append.mp hnd).2.2 z.id hzpre z.id (by simp) rfl
  · -- x precedes z causally: x is before z in the order — impossible
    have hsplit : s = (pre ++ u) ++ z :: (x :: w) := by rw [hs]
    have hxpv := happensBefore_mem_parentVersion G hvalid x.id z.id h z hzG rfl
    have hall := topo_parentVersion_available G s (pre ++ u) (x :: w) z hvalid ht hsplit
    obtain ⟨y, hy, hyid⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall x.id hxpv)
    have hnd' := ht.nodup
    rw [hsplit, List.map_append, List.map_cons, List.map_cons] at hnd'
    exact (List.nodup_append.mp hnd').2.2 y.id (List.mem_map.mpr ⟨y, hy, rfl⟩) x.id
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((eid_beq_iff _ _).mp hyid)

/-! ## Topological orders are preserved by swapping a parentless-before pair -/

/-- Swapping `z x` to `x z` keeps a topological order when `x`'s parents all
    precede both. -/
theorem topo_swap (G p w : EventGraph) (z x : Event)
    (ht : TopoOrder G (p ++ z :: x :: w))
    (hx : ∀ q ∈ x.parents, ∃ y ∈ p, y.id = q) : TopoOrder G (p ++ x :: z :: w) := by
  have hperm : (p ++ z :: x :: w).Perm (p ++ x :: z :: w) :=
    List.Perm.append_left _ (List.Perm.swap _ _ _)
  refine ⟨fun e he => ht.sub e (hperm.mem_iff.mpr he), ?_, ?_⟩
  · exact (hperm.map Event.id).nodup_iff.mp ht.nodup
  · apply topo_parents_of_index
    have hidx := topo_index_of_parents _ ht.parents
    intro n e hn q hq
    rcases Nat.lt_or_ge n p.length with h1 | h1
    · -- inside p
      have hn' : (p ++ z :: x :: w)[n]? = some e := by
        rw [List.getElem?_append_left h1] at hn ⊢; exact hn
      obtain ⟨y, hy, hyq⟩ := hidx n e hn' q hq
      refine ⟨y, ?_, hyq⟩
      rw [List.take_append_of_le_length (by omega)] at hy ⊢
      exact hy
    · rcases Nat.lt_or_ge n (p.length + 2) with h2 | h2
      · by_cases h3 : n = p.length
        · -- the element x
          subst h3
          rw [List.getElem?_append_right (by omega)] at hn
          simp at hn
          subst hn
          obtain ⟨y, hy, hyq⟩ := hx q hq
          exact ⟨y, by rw [List.take_append_of_le_length (by omega)]; simpa using hy, hyq⟩
        · -- the element z
          have h4 : n = p.length + 1 := by omega
          subst h4
          rw [List.getElem?_append_right (by omega)] at hn
          simp at hn
          subst hn
          have hz : (p ++ z :: x :: w)[p.length]? = some z := by simp
          obtain ⟨y, hy, hyq⟩ := hidx p.length z hz q hq
          refine ⟨y, ?_, hyq⟩
          rw [List.take_append_of_le_length (by omega)] at hy
          simp at hy
          rw [List.take_append]
          simp only [List.mem_append]
          left
          rw [List.take_of_length_le (by omega)]
          exact hy
      · -- inside w
        have hn' : (p ++ z :: x :: w)[n]? = some e := by
          rw [List.getElem?_append_right (by omega)] at hn ⊢
          obtain ⟨k, hk⟩ : ∃ k, n - p.length = k + 2 := ⟨n - p.length - 2, by omega⟩
          rw [hk] at hn ⊢
          simpa using hn
        obtain ⟨y, hy, hyq⟩ := hidx n e hn' q hq
        refine ⟨y, ?_, hyq⟩
        obtain ⟨k, hk⟩ : ∃ k, n = p.length + 2 + k := ⟨n - p.length - 2, by omega⟩
        subst hk
        rw [List.take_append] at hy ⊢
        simp only [List.take_of_length_le (show p.length ≤ p.length + 2 + k by omega),
          List.mem_append] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl hy
        · right
          have e1 : p.length + 2 + k - p.length = k + 2 := by omega
          rw [e1] at hy ⊢
          simp only [List.take_succ_cons, List.mem_cons] at hy ⊢
          rcases hy with hy | hy | hy
          · exact Or.inr (Or.inl hy)
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)

/-! ## The adjacent-swap law -/

/-- Any two adjacent events of a topological order can be exchanged (when the
    exchanged order is also topological) without changing the equivalence
    class of the replay. -/
def AdjacentSwapLaw (G : EventGraph) : Prop :=
  ∀ (pre post : EventGraph) (a b : Event) (ctx c₁ : ReplayContext),
    TopoOrder G (pre ++ a :: b :: post) → TopoOrder G (pre ++ b :: a :: post) →
    pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx →
    [a, b].foldlM (replayOneEvent G) ctx = some c₁ →
    ∃ c₂, [b, a].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂

/-- **B2, local form.** Two adjacent concurrent *insertions* can be exchanged.
    This is the only case of the adjacent-swap law not proved in this module
    (it is proved later: `insertionSwapLaw_of_canonical` with
    `insertionTraversalStep_holds`; see `adjacentSwapLaw_holds`); it is the
    CRDT commutativity property of the insertion scan. -/
def InsertionSwapLaw : Prop :=
  ∀ (G pre post : EventGraph) (a b : Event) (ctx c₁ : ReplayContext),
    StructurallyValid G →
    (∃ i v, a.op = .insert i v) → (∃ i v, b.op = .insert i v) →
    TopoOrder G (pre ++ a :: b :: post) → TopoOrder G (pre ++ b :: a :: post) →
    pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx →
    [a, b].foldlM (replayOneEvent G) ctx = some c₁ →
    ∃ c₂, [b, a].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂

theorem adjacentSwap_of_insertionSwap (hI : InsertionSwapLaw) (G : EventGraph)
    (hvalid : StructurallyValid G) : AdjacentSwapLaw G := by
  intro pre post a b ctx c₁ h₁ h₂ hr h
  by_cases hab : (∃ i v, a.op = .insert i v) ∧ (∃ i v, b.op = .insert i v)
  · exact hI G pre post a b ctx c₁ hvalid hab.1 hab.2 h₁ h₂ hr h
  · exact swap_adjacent G pre post a b ctx c₁ hvalid h₁ h₂ hr hab h

theorem adjacentSwap_of_nci (G : EventGraph) (hvalid : StructurallyValid G)
    (hnci : NoConcurrentInsertions G) : AdjacentSwapLaw G := by
  intro pre post a b ctx c₁ h₁ h₂ hr h
  apply swap_adjacent G pre post a b ctx c₁ hvalid h₁ h₂ hr _ h
  rintro ⟨ha, hb⟩
  have haG := h₁.sub a (by simp)
  have hbG := h₁.sub b (by simp)
  have hne : a.id ≠ b.id := by
    intro heq
    have hnd := h₁.nodup
    rw [List.map_append, List.map_cons, List.map_cons] at hnd
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (heq ▸ List.mem_cons_self ..)
  rcases hnci a haG b hbG hne ha hb with hab | hba
  · have hmem := happensBefore_mem_parentVersion G hvalid a.id b.id hab b hbG rfl
    have hno := pv_excludes_later G pre post b a hvalid h₂
    rw [(contains_eq_true_iff _ _).mpr hmem] at hno; cases hno
  · have hmem := happensBefore_mem_parentVersion G hvalid b.id a.id hba a haG rfl
    have hno := pv_excludes_later G pre post a b hvalid h₁
    rw [(contains_eq_true_iff _ _).mpr hmem] at hno; cases hno

/-- Moving `x` to the front past `u`. -/
theorem bubble_front (G : EventGraph) (hvalid : StructurallyValid G)
    (hswap : AdjacentSwapLaw G) (pre : EventGraph) (x : Event)
    (hpre : ∀ y ∈ parentVersionIds G x, y ∈ pre.map Event.id)
    (hxpar : ∀ p ∈ x.parents, ∃ y ∈ pre, y.id = p) :
    ∀ (n : Nat) (u w : EventGraph), u.length = n →
      ∀ (ctx c₁ : ReplayContext),
        TopoOrder G (pre ++ u ++ x :: w) →
        pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx →
        (u ++ x :: w).foldlM (replayOneEvent G) ctx = some c₁ →
        ∃ c₂, TopoOrder G (pre ++ x :: (u ++ w)) ∧
          (x :: (u ++ w)).foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  intro n
  induction n with
  | zero =>
      intro u w hu ctx c₁ ht _ h
      have : u = [] := List.length_eq_zero_iff.mp hu
      subst this
      exact ⟨c₁, by simpa using ht, by simpa using h, ctxEquiv_refl c₁⟩
  | succ n ih =>
      intro u w hu ctx c₁ ht hr h
      obtain ⟨u', z, rfl⟩ : ∃ u' z, u = u' ++ [z] := by
        rcases List.eq_nil_or_concat u with h0 | ⟨u', z, h'⟩
        · subst h0; simp at hu
        · exact ⟨u', z, by rw [h', List.concat_eq_append]⟩
      have hu' : u'.length = n := by simp at hu; omega
      rw [show (u' ++ [z]) ++ x :: w = u' ++ ([z, x] ++ w) by simp, List.foldlM_append] at h
      cases hcu : u'.foldlM (replayOneEvent G) ctx with
      | none => rw [hcu] at h; simp at h
      | some cu =>
          rw [hcu] at h
          change ([z, x] ++ w).foldlM (replayOneEvent G) cu = some c₁ at h
          rw [List.foldlM_append] at h
          have hru : (pre ++ u').foldlM (replayOneEvent G) emptyReplayContext = some cu := by
            rw [List.foldlM_append, hr]; simpa using hcu
          cases hd : [z, x].foldlM (replayOneEvent G) cu with
          | none => rw [hd] at h; simp at h
          | some d =>
              rw [hd] at h
              change w.foldlM (replayOneEvent G) d = some c₁ at h
              have ht₁ : TopoOrder G ((pre ++ u') ++ z :: x :: w) := by
                simpa [List.append_assoc] using ht
              have hxpar' : ∀ q ∈ x.parents, ∃ y ∈ pre ++ u', y.id = q := by
                intro q hq
                obtain ⟨y, hy, hyq⟩ := hxpar q hq
                exact ⟨y, List.mem_append_left _ hy, hyq⟩
              have ht₂ := topo_swap G (pre ++ u') w z x ht₁ hxpar'
              obtain ⟨d', hd', hdd⟩ := hswap (pre ++ u') w z x cu d ht₁ ht₂ hru hd
              have hrd : ((pre ++ u') ++ [z, x]).foldlM (replayOneEvent G) emptyReplayContext =
                  some d := by rw [List.foldlM_append, hru]; simpa using hd
              have hrd' : ((pre ++ u') ++ [x, z]).foldlM (replayOneEvent G) emptyReplayContext =
                  some d' := by rw [List.foldlM_append, hru]; simpa using hd'
              obtain ⟨c₁', hc₁', heq₁⟩ := fold_equiv G hvalid w _ _ d d' c₁
                (by simpa [List.append_assoc] using ht₁) (by simpa [List.append_assoc] using ht₂)
                hrd hrd' hdd h
              have hfold' : (u' ++ x :: (z :: w)).foldlM (replayOneEvent G) ctx = some c₁' := by
                rw [show u' ++ x :: z :: w = u' ++ ([x, z] ++ w) by simp, List.foldlM_append, hcu]
                simp only [Option.bind_eq_bind, Option.bind_some]
                rw [List.foldlM_append, hd']
                simpa using hc₁'
              obtain ⟨c₂, htc₂, hc₂, heq₂⟩ := ih u' (z :: w) hu' ctx c₁' (by simpa [List.append_assoc] using ht₂)
                hr hfold'
              refine ⟨c₂, by simpa [List.append_assoc] using htc₂, ?_, ctxEquiv_trans heq₁ heq₂⟩
              simpa [List.append_assoc] using hc₂

/-- **Order independence** (given the adjacent-swap law, e.g. without concurrent
    insertions). After a common prefix, any two topological orders of the same
    events replay to equivalent contexts. -/
theorem order_independence (G : EventGraph) (hvalid : StructurallyValid G)
    (hswap : AdjacentSwapLaw G) :
    ∀ (n : Nat) (r₁ r₂ pre : EventGraph) (ctx c₁ : ReplayContext), r₂.length = n →
      TopoOrder G (pre ++ r₁) → TopoOrder G (pre ++ r₂) → (∀ e, e ∈ r₁ ↔ e ∈ r₂) →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx →
      r₁.foldlM (replayOneEvent G) ctx = some c₁ →
      ∃ c₂, r₂.foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  intro n
  induction n with
  | zero =>
      intro r₁ r₂ pre ctx c₁ hlen _ _ hmem _ h
      have h2 : r₂ = [] := List.length_eq_zero_iff.mp hlen
      subst h2
      have h1 : r₁ = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e he => by
        simpa using (hmem e).mp he)
      subst h1
      exact ⟨c₁, h, ctxEquiv_refl c₁⟩
  | succ n ih =>
      intro r₁ r₂ pre ctx c₁ hlen ht₁ ht₂ hmem hr h
      obtain ⟨x, r₂', rfl⟩ : ∃ x r₂', r₂ = x :: r₂' := by
        cases r₂ with
        | nil => simp at hlen
        | cons x r => exact ⟨x, r, rfl⟩
      have hx₁ : x ∈ r₁ := (hmem x).mpr (List.mem_cons_self ..)
      obtain ⟨u, w, hr₁⟩ := List.append_of_mem hx₁
      subst hr₁
      have hxpar : ∀ q ∈ x.parents, ∃ y ∈ pre, y.id = q :=
        fun q hq => ht₂.parents pre x r₂' rfl q hq
      have hpre : ∀ y ∈ parentVersionIds G x, y ∈ pre.map Event.id := by
        have hall := topo_parentVersion_available G _ pre r₂' x hvalid ht₂ rfl
        intro y hy
        obtain ⟨z, hz, hzid⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
        exact List.mem_map.mpr ⟨z, hz, (eid_beq_iff _ _).mp hzid⟩
      obtain ⟨c, htc, hc, heq₁⟩ := bubble_front G hvalid hswap pre x hpre hxpar u.length u w rfl
        ctx c₁ (by simpa [List.append_assoc] using ht₁) hr h
      -- split off the first step
      simp only [List.foldlM_cons] at hc
      cases hcx : replayOneEvent G ctx x with
      | none => rw [hcx] at hc; simp at hc
      | some cx =>
          rw [hcx] at hc
          change (u ++ w).foldlM (replayOneEvent G) cx = some c at hc
          have hrx : (pre ++ [x]).foldlM (replayOneEvent G) emptyReplayContext = some cx := by
            rw [List.foldlM_append, hr]; simp [hcx]
          -- membership of the tails
          have hnd₁ := ht₁.nodup
          have hnd₂ := ht₂.nodup
          have hmem' : ∀ e, e ∈ u ++ w ↔ e ∈ r₂' := by
            intro e
            constructor
            · intro he
              have : e ∈ x :: r₂' := (hmem e).mp (by
                rcases List.mem_append.mp he with h' | h'
                · exact List.mem_append_left _ h'
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h'))
              rcases List.mem_cons.mp this with hex | hr'
              · exfalso
                subst hex
                rw [List.map_append, List.map_append, List.map_cons] at hnd₁
                have hnd' := (List.nodup_append.mp hnd₁).2.1
                rw [List.nodup_append, List.nodup_cons] at hnd'
                rcases List.mem_append.mp he with h' | h'
                · exact hnd'.2.2 e.id (List.mem_map.mpr ⟨e, h', rfl⟩) e.id
                    (List.mem_cons_self ..) rfl
                · exact hnd'.2.1.1 (List.mem_map.mpr ⟨e, h', rfl⟩)
              · exact hr'
            · intro he
              have : e ∈ u ++ x :: w := (hmem e).mpr (List.mem_cons_of_mem _ he)
              rcases List.mem_append.mp this with h' | h'
              · exact List.mem_append_left _ h'
              · rcases List.mem_cons.mp h' with hex | hw
                · exfalso
                  subst hex
                  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd₂
                  exact hnd₂.2.1.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
                · exact List.mem_append_right _ hw
          obtain ⟨c₂, hc₂, heq₂⟩ := ih (u ++ w) r₂' (pre ++ [x]) cx c (by simp at hlen; omega)
            (by simpa [List.append_assoc] using htc) (by simpa [List.append_assoc] using ht₂)
            hmem' hrx hc
          refine ⟨c₂, ?_, ctxEquiv_trans heq₁ heq₂⟩
          simp only [List.foldlM_cons, hcx]
          exact hc₂

end EgWalker
