import EgWalker.Proofs.Optimization.OptimizedEquiv

/-!
# Cheaper critical-version detection is equivalent

* `criticalAfterFast_eq`: on a graph with valid parents, for an event `e` of the
  graph, `criticalAfterFast = criticalAfter`. If every replayed event lies in
  `e`'s version and `e` lies in a later event `f`'s causal past, then every
  replayed event lies in `f`'s causal past (`causalClosureIds_trans`).
* `optimized_fast_eq`: `replayOptFastState G = replayEgWalkerState G` for every
  structurally valid `G`.

The optimization semantics (`optStep`, `clearHistory`) is unchanged; only the
test that triggers clearing is computed differently.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem criticalAfterFast_eq (G : EventGraph) (hvp : ValidParents G) (done : EventGraph)
    (e : Event) (he : e ∈ G) (rest : EventGraph) :
    criticalAfterFast G done e rest = criticalAfter G done e rest := by
  unfold criticalAfterFast criticalAfter
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf x hx => ?_⟩
    have hx1 := mem_of_contains (h1 x hx)
    have hef := mem_of_contains (h2 f hf)
    apply contains_of_mem
    rcases List.mem_cons.mp hx1 with hxe | hxV
    · rw [hxe]; exact hef
    · exact causalClosureIds_trans G hvp f.parents e he hef x.id hxV
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun f hf => h2 f hf e (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem optWalkFast_eq (G : EventGraph) (hvp : ValidParents G) :
    ∀ (rest done : EventGraph) (c : OptContext), (∀ f ∈ rest, f ∈ G) →
      optWalkFast G done rest c = optWalk G done rest c := by
  intro rest
  induction rest with
  | nil => intro done c _; rfl
  | cons e rest ih =>
      intro done c hG
      simp only [optWalkFast, optWalk]
      rw [criticalAfterFast_eq G hvp done e (hG e (List.mem_cons_self ..)) rest]
      cases optStep G c e with
      | none => rfl
      | some c' =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          exact ih _ _ (fun f hf => hG f (List.mem_cons_of_mem _ hf))

/-- **The fast-detection optimized replay equals basic replay** on every
    structurally valid graph. -/
theorem optimized_fast_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayOptFastState G = replayEgWalkerState G := by
  rw [← optimized_replay_eq]
  unfold replayOptFastState replayOptState
  cases hs : topologicalEvents G with
  | none => rfl
  | some sch =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [optWalkFast_eq G hvalid.2.1 sch [] emptyOptContext
        (fun f hf => topologicalEvents_only_input_events G sch f hs hf)]

theorem optimized_fast_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayOptFast G = replayEgWalker G := by
  unfold replayOptFast replayEgWalker; rw [optimized_fast_eq G hvalid]

theorem optimized_fast_tagged_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayOptFastTagged G = replayEgWalkerTagged G := by
  unfold replayOptFastTagged replayEgWalkerTagged; rw [optimized_fast_eq G hvalid]

theorem optWalkMemo_eq (G : EventGraph) : ∀ (rest done : EventGraph) (c : OptContext),
    optWalkMemo G done (rest.map (fun f => (f, parentVersionIds G f))) c = optWalkFast G done rest c := by
  intro rest
  induction rest with
  | nil => intro done c; rfl
  | cons e rest ih =>
      intro done c
      simp only [List.map_cons, optWalkMemo, optWalkFast]
      have hcrit : ((done ++ [e]).all (fun x => (e.id :: parentVersionIds G e).contains x.id) &&
          (rest.map (fun f => (f, parentVersionIds G f))).all (fun p => p.2.contains e.id)) =
          criticalAfterFast G done e rest := by
        unfold criticalAfterFast; rw [List.all_map]; rfl
      rw [hcrit]
      cases optStep G c e with
      | none => rfl
      | some c' => simp only [Option.bind_eq_bind, Option.bind_some]; exact ih _ _

/-- **The memoized optimized replay equals basic replay** on every structurally
    valid graph. -/
theorem optimized_memo_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayOptMemoState G = replayEgWalkerState G := by
  rw [← optimized_fast_eq G hvalid]
  unfold replayOptMemoState replayOptFastState
  cases topologicalEvents G with
  | none => rfl
  | some sch => simp only [Option.bind_eq_bind, Option.bind_some]; rw [optWalkMemo_eq]

theorem optimized_memo_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    replayOptMemo G = replayEgWalker G := by
  unfold replayOptMemo replayEgWalker; rw [optimized_memo_eq G hvalid]

/-! ## The strong list specification for the memoized optimized replay -/

def egWalkerReplayOptMemo (G : EventGraph) : TaggedDocument :=
  ((replayOptMemoState G).map (fun s => effectTaggedDocument s.items)).getD []

theorem egWalkerOptMemo_satisfies_strong_list_spec : StrongListSpec egWalkerReplayOptMemo :=
  strongListSpec_of_tagged_eq _ fun G hv => by
    unfold replayEgWalkerTagged; rw [optimized_memo_eq G hv]

end EgWalker
