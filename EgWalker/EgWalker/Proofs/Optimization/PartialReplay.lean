import EgWalker.Proofs.Fugue.InsertionTraversal

/-!
# Partial replay from a stored checkpoint

A peer that has already replayed some events can keep the resulting replay
context, its *checkpoint*. When further events arrive, it replays only those
events from the checkpoint instead of replaying the whole history again.

`partial_replay` shows this is correct. Let `pre ++ rest` be **any**
topological order of the full graph. If `ctx` is the checkpoint after `pre`,
then replaying `rest` from `ctx` succeeds and yields exactly the document of
the full replay `replayEgWalkerTagged G`.

The proof uses order independence, which is now unconditional because
`InsertionSwapLaw` holds (`insertionTraversalStep_holds`). Replay along any two
topological orders gives contexts with the same record cores, and the effect
document depends only on those cores.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- **The adjacent-swap law holds for every structurally valid graph.** -/
theorem adjacentSwapLaw_holds (G : EventGraph) (hvalid : StructurallyValid G) : AdjacentSwapLaw G :=
  adjacentSwap_of_insertionSwap
    (insertionSwapLaw_of_canonical
      (canonical_of_traversal (traversalInvariant_of_step insertionTraversalStep_holds))) G hvalid

theorem effect_of_core : ∀ (l₁ l₂ : MergeItems), l₁.map itemCore = l₂.map itemCore →
    effectTaggedDocument l₁ = effectTaggedDocument l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x r ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp at h
      | cons y r' =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hid : x.id = y.id := congrArg (fun c => c.1) h.1
          have hv : x.value = y.value := congrArg (fun c => c.2.1) h.1
          have he : x.effectVisible = y.effectVisible := congrArg (fun c => c.2.2.1) h.1
          have ihr := ih r' h.2
          unfold effectTaggedDocument at ihr ⊢
          simp only [List.filter_cons, visibleInEffect, he]
          by_cases hy : y.effectVisible = true
          · simp [hy, ihr, hid, hv]
          · simp [hy, ihr]

/-- **Partial replay is correct.** Resuming from the checkpoint after any
    topological prefix reproduces the full replay's document. -/
theorem partial_replay (G : EventGraph) (hvalid : StructurallyValid G) (s : MergeState)
    (hs : replayEgWalkerState G = some s) (pre rest : EventGraph)
    (ht : TopoOrder G (pre ++ rest)) (hcov : ∀ e ∈ G, e ∈ pre ++ rest) (ctx : ReplayContext)
    (hpre : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    ∃ c, rest.foldlM (replayOneEvent G) ctx = some c ∧
      some (effectTaggedDocument c.merge.items) = replayEgWalkerTagged G := by
  unfold replayEgWalkerState at hs
  cases hsch : topologicalEvents G with
  | none => simp [hsch] at hs
  | some sch =>
      cases hf : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext with
      | none => simp [hsch, hf] at hs
      | some c0 =>
          simp [hsch, hf] at hs
          have hf' : sch.foldlM (replayOneEvent G) emptyReplayContext = some c0 := hf
          have hmem : ∀ e, e ∈ sch ↔ e ∈ pre ++ rest := by
            intro e
            rw [mem_schedule_iff G sch hvalid hsch]
            exact ⟨hcov e, ht.sub e⟩
          obtain ⟨c2, h2, heq⟩ := order_independence G hvalid (adjacentSwapLaw_holds G hvalid)
            (pre ++ rest).length sch (pre ++ rest) [] emptyReplayContext c0 rfl
            (by simpa using topoOrder_of_schedule G sch hsch) (by simpa using ht) hmem rfl hf'
          rw [List.foldlM_append, hpre] at h2
          refine ⟨c2, h2, ?_⟩
          unfold replayEgWalkerTagged replayEgWalkerState
          simp only [hsch, hf, Option.bind_some, Option.pure_def, Option.map_some, Option.bind_eq_bind]
          rw [effect_of_core _ _ heq.items]

end EgWalker
