import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Simulation.ReplayFolds

/-!
# The memoized-closure replay equals the basic replay

* `replayOneEvent_eq_with`: the basic step is the step with
  `parentVersionIds G e` as its target.
* `replayOneEventWith_congr`: steps with membership-equal targets give related contexts.
* `closureTable_verEq`: the memoized table has the same members as
  `parentVersionIds`, by the one-step unfolding of causal closure
  (`closure_unfold`).
* **`fast_replay_eq`**: `replayFastState G = replayEgWalkerState G` for every
  structurally valid `G`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem replayOneEvent_eq_with (G : EventGraph) (c : ReplayContext) (e : Event) :
    replayOneEvent G c e = replayOneEventWith (parentVersionIds G e) c e := rfl

theorem replayOneEventWith_congr (T₁ T₂ : List EventId) (hT : VerEq T₁ T₂)
    (c₁ c₂ c₁' : ReplayContext) (e : Event) (hrel : CtxRel c₁ c₂)
    (hrun : replayOneEventWith T₁ c₁ e = some c₁') :
    ∃ c₂', replayOneEventWith T₂ c₂ e = some c₂' ∧ CtxRel c₁' c₂' := by
  obtain ⟨hm, ha, hv⟩ := hrel
  have hprep : prepareWith c₂.merge c₂.applied c₂.prepareVersion T₂ =
      prepareWith c₁.merge c₁.applied c₁.prepareVersion T₁ := by
    unfold prepareWith
    rw [← hm, ← ha, all_congr_verEq _ _ hT, changePrepareVersion_congr _ _ _ _ _ _ hv hT]
  unfold replayOneEventWith at hrun ⊢
  rw [hprep]
  cases hp : prepareWith c₁.merge c₁.applied c₁.prepareVersion T₁ with
  | none => rw [hp] at hrun; cases hrun
  | some p =>
      rw [hp] at hrun
      simp only [Option.bind_eq_bind, Option.bind_some] at hrun ⊢
      cases hm' : applyNewEvent p e with
      | none => rw [hm'] at hrun; cases hrun
      | some m =>
          rw [hm'] at hrun
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hrun ⊢
          subst hrun
          refine ⟨_, rfl, rfl, by simp [ha], ?_⟩
          intro y; rw [contains_cons_eid, contains_cons_eid, hT y]

/-! ## Membership in the memoized table -/

theorem unionIds_mem (acc xs : List EventId) (x : EventId) :
    x ∈ unionIds acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  unfold unionIds
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hy : acc.contains y = true
      · rw [ite_eq_left hy]
        have hyacc := mem_of_contains hy
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl hyacc
            · exact Or.inr h
      · rw [ite_eq_right hy]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_assoc]

theorem pvFromTable_mem (table : List (EventId × List EventId)) (e : Event) (x : EventId) :
    x ∈ pvFromTable table e ↔ ∃ p ∈ e.parents, x = p ∨ x ∈ (table.lookup p).getD [] := by
  unfold pvFromTable
  suffices h : ∀ (ps : List EventId) (acc : List EventId),
      x ∈ ps.foldl (fun acc p => unionIds (unionIds acc [p]) ((table.lookup p).getD [])) acc ↔
        x ∈ acc ∨ ∃ p ∈ ps, x = p ∨ x ∈ (table.lookup p).getD [] by
    rw [h e.parents []]; simp
  intro ps
  induction ps with
  | nil => intro acc; simp
  | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, unionIds_mem, unionIds_mem]
      simp only [List.mem_cons]
      simp only [List.not_mem_nil, or_false]
      constructor
      · rintro (((h | h) | h) | ⟨q, hq, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inl rfl, Or.inl h⟩
        · exact Or.inr ⟨p, Or.inl rfl, Or.inr h⟩
        · exact Or.inr ⟨q, Or.inr hq, h⟩
      · rintro (h | ⟨q, hq | hq, h⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · subst hq
          rcases h with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨q, hq, h⟩

/-- **One-step unfolding of causal closure.** -/
theorem closure_unfold (G : EventGraph) (hvalid : StructurallyValid G) (F : List EventId) (x : EventId) :
    x ∈ causalClosureIds G F ↔
      ∃ p ∈ F, x = p ∨ ∃ ep ∈ G, ep.id = p ∧ x ∈ parentVersionIds G ep := by
  rw [← inVersion_iff_mem_closure G hvalid.2.1]
  unfold InVersion
  constructor
  · rintro (hx | ⟨tip, htip, hb⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · obtain ⟨et, het, hetid⟩ := hb_target G x tip hb
      refine ⟨tip, htip, Or.inr ⟨et, het, hetid, ?_⟩⟩
      unfold parentVersionIds
      rw [← inVersion_iff_mem_closure G hvalid.2.1]
      exact hb_last G hvalid.1 et het x tip hb hetid.symm
  · rintro ⟨p, hp, rfl | ⟨ep, hep, hepid, hx⟩⟩
    · exact Or.inl hp
    · right
      refine ⟨p, hp, ?_⟩
      unfold parentVersionIds at hx
      rw [← inVersion_iff_mem_closure G hvalid.2.1] at hx
      rcases hx with hx | ⟨q, hq, hb⟩
      · exact HappensBefore.direct ⟨ep, hep, hepid, hx⟩
      · exact HappensBefore.trans hb (HappensBefore.direct ⟨ep, hep, hepid, hq⟩)

theorem closureTable_append (sch : EventGraph) (e : Event) :
    closureTable (sch ++ [e]) = closureTable sch ++ [(e.id, pvFromTable (closureTable sch) e)] := by
  unfold closureTable; rw [List.foldl_append]; rfl

theorem closureTable_keys_gen (sch : EventGraph) :
    ∀ t : List (EventId × List EventId),
      (sch.foldl (fun t e => t ++ [(e.id, pvFromTable t e)]) t).map Prod.fst =
        t.map Prod.fst ++ sch.map Event.id := by
  induction sch with
  | nil => intro t; simp
  | cons e rest ih => intro t; simp only [List.foldl_cons]; rw [ih]; simp

theorem closureTable_keys (sch : EventGraph) : (closureTable sch).map Prod.fst = sch.map Event.id := by
  unfold closureTable; rw [closureTable_keys_gen]; simp

/-- **The memoized table has the members of `parentVersionIds`.** -/
theorem closureTable_verEq (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (ht : TopoOrder G sch) :
    ∀ n, n ≤ sch.length → ∀ e ∈ sch.take n, ∃ L, (closureTable (sch.take n)).lookup e.id = some L ∧
      VerEq L (parentVersionIds G e) := by
  intro n
  induction n with
  | zero => intro _ e he; simp at he
  | succ n ih =>
      intro hn e he
      have hlt : n < sch.length := by omega
      have htake : sch.take (n + 1) = sch.take n ++ [sch[n]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      rw [htake, closureTable_append]
      rw [htake] at he
      have hsplit : sch = sch.take n ++ sch[n] :: sch.drop (n + 1) := by simp
      rcases List.mem_append.mp he with he | he
      · obtain ⟨L, hL, hV⟩ := ih (by omega) e he
        exact ⟨L, lookup_append_some _ _ _ _ hL, hV⟩
      · simp at he; subst he
        have hnot : sch[n].id ∉ (closureTable (sch.take n)).map Prod.fst := by
          rw [closureTable_keys]
          intro hm
          obtain ⟨y, hy, hyid⟩ := List.mem_map.mp hm
          exact topo_fresh_at_prefix G sch _ _ sch[n] ht hsplit y hy hyid
        refine ⟨pvFromTable (closureTable (sch.take n)) sch[n], ?_, ?_⟩
        · rw [List.lookup_append, lookup_none_of_not_mem _ _ hnot]
          simp [List.lookup_cons, (eid_beq_iff _ _).mpr rfl]
        · intro x
          apply Bool.eq_iff_iff.mpr
          rw [contains_eq_true_iff, contains_eq_true_iff, pvFromTable_mem]
          show (∃ p ∈ sch[n].parents, x = p ∨ x ∈ ((closureTable (sch.take n)).lookup p).getD []) ↔
            x ∈ causalClosureIds G sch[n].parents
          rw [closure_unfold G hvalid]
          apply exists_congr; intro p
          apply and_congr_right; intro hp
          apply or_congr_right
          -- the parent was scheduled earlier
          obtain ⟨q, hq, hqid⟩ := ht.parents _ sch[n] _ hsplit p hp
          obtain ⟨L, hL, hV⟩ := ih (by omega) q hq
          rw [← hqid, hL, Option.getD_some]
          have hqG : q ∈ G := ht.sub q (by rw [hsplit]; exact List.mem_append_left _ hq)
          constructor
          · intro hx
            refine ⟨q, hqG, rfl, ?_⟩
            have := hV x; rw [contains_of_mem hx] at this
            exact mem_of_contains this.symm
          · rintro ⟨ep, hep, hepid, hx⟩
            have : ep = q := graph_event_eq_of_id G hvalid.1 ep q hep hqG hepid
            subst this
            have := hV x; rw [contains_of_mem hx] at this
            exact mem_of_contains this

/-- **One step of the memoized replay**: with a table entry that has the
    members of the parent version, the basic and the memoized step both fail
    or both succeed, with `CtxRel`-related results. -/
theorem fast_step (G : EventGraph) (T : List EventId) (hT : VerEq (parentVersionIds G e) T)
    (c₁ c₂ : ReplayContext) (hrel : CtxRel c₁ c₂) :
    Option.Rel CtxRel (replayOneEvent G c₁ e) (replayOneEventWith T c₂ e) := by
  rw [replayOneEvent_eq_with]
  apply optRel_of_forward_backward
  · intro m₁ hm₁; exact replayOneEventWith_congr _ _ hT c₁ c₂ m₁ e hrel hm₁
  · intro m₂ hm₂
    obtain ⟨m₁, hm₁, _⟩ := replayOneEventWith_congr _ _ (fun y => (hT y).symm) c₂ c₁ m₂ e
      ⟨hrel.1.symm, hrel.2.1.symm, fun y => (hrel.2.2 y).symm⟩ hm₂
    exact ⟨m₁, hm₁⟩

/-- **The memoized-closure replay computes exactly the basic replay's state**
    on every structurally valid graph. -/
theorem fast_replay_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayFastState G = replayEgWalkerState G := by
  cases hsch : topologicalEvents G with
  | none =>
      unfold replayFastState replayEgWalkerState; rw [hsch]; rfl
  | some sch =>
      have ht := topoOrder_of_schedule G sch hsch
      have hW : ∀ e ∈ sch, VerEq (parentVersionIds G e) (((closureTable sch).lookup e.id).getD []) := by
        intro e he
        obtain ⟨L, hL, hV⟩ := closureTable_verEq G hvalid sch ht sch.length (Nat.le_refl _) e
          (by rw [List.take_length]; exact he)
        rw [List.take_length] at hL
        rw [hL, Option.getD_some]
        intro y; exact (hV y).symm
      have H := lockstep sch (fun _ => replayOneEvent G)
        (fun _ c e => replayOneEventWith (((closureTable sch).lookup e.id).getD []) c e)
        (fun _ => CtxRel) (fun _ e c₁ c₂ he hrel => fast_step G _ (hW e (List.mem_of_getElem? he)) c₁ c₂ hrel)
        sch 0 emptyReplayContext emptyReplayContext (by simp) ⟨rfl, rfl, fun _ => rfl⟩
      have hF : replayFastState G =
          (ifold (fun _ c e => replayOneEventWith (((closureTable sch).lookup e.id).getD []) c e)
            0 sch emptyReplayContext).map (·.merge) := by
        unfold replayFastState
        simp only [hsch, Option.bind_eq_bind, Option.bind_some, fastFold_eq_ifold _ 0]
        cases ifold (fun _ c e => replayOneEventWith (((closureTable sch).lookup e.id).getD []) c e)
          0 sch emptyReplayContext <;> rfl
      rw [hF, replayEgWalkerState_ifold hsch]
      exact (optRel_map_eq H _ _ (fun _ _ h => h.1)).symm

theorem fast_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayFast G = replayEgWalker G := by
  unfold replayFast replayEgWalker; rw [fast_replay_eq G hvalid]

theorem fast_tagged_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayFastTagged G = replayEgWalkerTagged G := by
  unfold replayFastTagged replayEgWalkerTagged; rw [fast_replay_eq G hvalid]

/-! ## The strong list specification for the memoized replay -/

def egWalkerReplayFast (G : EventGraph) : TaggedDocument := (replayFastTagged G).getD []

theorem egWalkerFast_satisfies_strong_list_spec : StrongListSpec egWalkerReplayFast :=
  strongListSpec_of_tagged_eq replayFastTagged fun G hv => (fast_tagged_eq G hv).symm

end EgWalker
