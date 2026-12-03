import EgWalker.Proofs.Spec.RestrictionLaw

/-!
# Transferring the strong list specification

`StrongListSpec` applies the replay function only to structurally valid graphs
when the input graph is valid: the graph itself, local histories, and causal
pasts inside them. So two replay functions that agree on every structurally
valid graph satisfy the specification together (`strongListSpec_of_agree`).

This is the single principle by which every optimized executable inherits the
specification from the basic one (`egWalker_satisfies_strong_list_spec`). Each
optimization module ends with its own corollary:
* `egWalkerOpt_satisfies_strong_list_spec` (`OptimizedEquiv`);
* `egWalkerOptMemo_satisfies_strong_list_spec` (`OptimizedFast`);
* `egWalkerFast_satisfies_strong_list_spec` (`FastReplayEquiv`);
* `egWalkerOnline_satisfies_strong_list_spec` (`TombstoneOnline`);
* `egWalkerFullClearing_satisfies_strong_list_spec` (`FullClearingSpec`);
* `egWalkerRepeatedClearing_satisfies_strong_list_spec` (`RepeatedFullClearing`).

The principle itself depends only on the specification and on the fact that
local histories and causal pasts are closed sub-histories (`RestrictionLaw`),
not on the algorithm.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem eventsBefore_structurallyValid (G : EventGraph) (hvalid : StructurallyValid G) (e : Event) :
    StructurallyValid (eventsBefore G e) := by
  rw [eventsBefore_eq_causalPast G hvalid.2.1]
  exact closedSub_structurallyValid G _ hvalid (causalPast_closedSub G hvalid e.parents)

theorem localHistory_valid (G : EventGraph) (hvalid : StructurallyValid G) (e : Event) (he : e ∈ G) :
    StructurallyValid (localHistory G e) :=
  closedSub_structurallyValid G _ hvalid (localHistory_closedSub G hvalid e he)

/-- **Replays that agree on structurally valid graphs satisfy the strong list
    specification together.** -/
theorem strongListSpec_of_agree (f g : EventGraph → TaggedDocument)
    (h : ∀ G, StructurallyValid G → f G = g G) (hf : StrongListSpec f) : StrongListSpec g := by
  intro G hG
  obtain ⟨hsv, hvi⟩ := hG
  have hvi' : ValidIndices f G := by
    intro e he
    rw [h _ (eventsBefore_structurallyValid G hsv e)]
    exact hvi e he
  obtain ⟨order, hord, hall⟩ := hf G ⟨hsv, hvi'⟩
  refine ⟨order, hord, ?_⟩
  intro e he
  obtain ⟨hce, hro, hcip⟩ := hall e he
  have hH := localHistory_valid G hsv e he
  have hdoc : f (localHistory G e) = g (localHistory G e) := h _ hH
  have hdel : ∀ id c, Deletes f (localHistory G e) id c ↔ Deletes g (localHistory G e) id c := by
    intro id c
    unfold Deletes
    constructor
    · rintro ⟨e', he', i, hop, hi⟩
      exact ⟨e', he', i, hop, by rw [← h _ (eventsBefore_structurallyValid _ hH e')]; exact hi⟩
    · rintro ⟨e', he', i, hop, hi⟩
      exact ⟨e', he', i, hop, by rw [h _ (eventsBefore_structurallyValid _ hH e')]; exact hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro id c
    show (id, c) ∈ g (localHistory G e) ↔ _
    rw [← hdoc, hce id c, hdel id c]
  · show RespectsListOrder order (g (localHistory G e))
    rw [← hdoc]; exact hro
  · show CorrectInsertionPosition e (g (localHistory G e))
    rw [← hdoc]; exact hcip

end EgWalker
