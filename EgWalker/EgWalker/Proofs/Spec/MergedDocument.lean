import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Reorder.InputPermutation

/-!
# The merged document

`StrongListSpec` (like Attiya et al.'s specification) constrains the document
*after each event*: the replay of that event's local history. The merged
document of a graph with several concurrent heads is not the result of any
event, so the main theorem does not mention it by name.

This module states its correctness directly. It is a corollary of lemmas
already used by the main theorem (`correctElements_of_replay`,
`respects_of_restriction`, `restrictionLaw_holds`, `validListOrder_of_nodup`);
no existing statement is changed. The global list order is the order of the
records in the final merge state, the same order the proof of
`egWalker_satisfies_strong_list_spec` uses, so the merged document and every
event's local document agree with **one** order.

`merged_document_correct_of_perm` combines this with input-permutation
independence (`replay_input_permutation`): a replica that holds the events of
`G` in any list order computes a document that is correct for `G`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- **Correctness of the merged document.** For a structurally valid graph `G`
    whose executable replay succeeds with tagged document `doc`:
    * `doc` contains exactly the inserted and not-deleted elements of `G`
      (deletions interpreted in each author's version), and
    * there is one strict total order on the insertions of `G` that `doc`
      respects and that the document of every event's local history respects.
    The validity of `G`'s indices is not assumed: it follows from success
    (`egWalkerReplay_valid_iff_succeeds`). -/
theorem merged_document_correct (G : EventGraph) (hvalid : StructurallyValid G)
    (doc : TaggedDocument) (hrun : replayEgWalkerTagged G = some doc) :
    CorrectElements egWalkerReplay G doc ∧
    ∃ order : EventId → EventId → Prop,
      ValidListOrder G order ∧ RespectsListOrder order doc ∧
      ∀ e ∈ G, RespectsListOrder order (egWalkerReplay (localHistory G e)) := by
  obtain ⟨sG, hsG, hdoc⟩ : ∃ s, replayEgWalkerState G = some s ∧
      effectTaggedDocument s.items = doc := by
    unfold replayEgWalkerTagged at hrun
    cases h : replayEgWalkerState G with
    | none => rw [h] at hrun; cases hrun
    | some s => rw [h] at hrun; exact ⟨s, rfl, Option.some.inj hrun⟩
  subst hdoc
  have hB : RestrictsBelow G := restrictsBelow_of_valid G hvalid
  refine ⟨correctElements_of_replay G hB hvalid sG hsG, ?_⟩
  -- the order of the final record list, as in `strongListSpecAt_of_restrictsBelow`
  have hnd : (sG.items.map MergeItem.id).Nodup :=
    replayEgWalkerState_preserves_unique_ids G sG hsG
  have hins : ∀ a ca, Inserts G a ca → a ∈ sG.items.map MergeItem.id := by
    intro a ca ⟨e, he, i, heid, hop⟩
    have hrun0 := hsG
    unfold replayEgWalkerState at hrun0
    cases hsch : topologicalEvents G with
    | none => simp [hsch] at hrun0
    | some sch =>
        cases hf : sch.foldlM (replayOneEvent G) emptyReplayContext with
        | none => simp [hsch, hf] at hrun0
        | some ctx =>
            simp [hsch, hf] at hrun0
            subst hrun0
            have happlied : ctx.applied = sch := (replayFold_prefix_shape G sch ctx hf).1
            have hmat := materialised_prefix G sch hvalid (topoOrder_of_schedule G sch hsch) sch
              [] [] emptyReplayContext ctx (by simp) rfl (walkInvariant_empty G)
              (by refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hf
            rw [happlied] at hmat
            obtain ⟨x, hx, hxid⟩ := hmat.1 e (event_in_schedule G sch hvalid hsch e he) i ca hop
            exact List.mem_map.mpr ⟨x, hx, hxid.trans heid⟩
  refine ⟨listOrderOf (sG.items.map MergeItem.id), validListOrder_of_nodup G _ hnd hins, ?_, ?_⟩
  · -- the merged document: the whole graph is a closed sub-history of itself
    obtain ⟨sY, hY, hres⟩ := hB G G sG (closedSub_refl G hvalid) (closedSub_refl G hvalid) hsG
    rw [hsG] at hY
    cases hY
    exact respects_of_restriction sG sG G hres
  · -- every event's local document: a restriction of the full replay
    intro e he
    have hHvalid := localHistory_structurallyValid G hvalid e he
    have hHsub : ClosedSubHistory G (localHistory G e) := by
      rw [localHistory_eq G hvalid.2.1]
      refine ⟨?_, hHvalid.1, hHvalid.2.1⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · rw [h]; exact he
      · exact ((mem_causalPast G _ y).mp h).1
    obtain ⟨sH, hsH, hres⟩ := hB G (localHistory G e) sG (closedSub_refl G hvalid) hHsub hsG
    have hdocH : egWalkerReplay (localHistory G e) = effectTaggedDocument sH.items := by
      show (replayEgWalkerTagged (localHistory G e)).getD [] = _
      unfold replayEgWalkerTagged
      rw [hsH]; rfl
    rw [hdocH]
    exact respects_of_restriction sH sG _ hres

/-- **Merged-document correctness for any delivery order.** If a replica holds
    the events of a structurally valid graph `G` as any permutation `H`, the
    document it computes is correct for `G` in the sense of
    `merged_document_correct`. -/
theorem merged_document_correct_of_perm {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) (doc : TaggedDocument)
    (hrun : replayEgWalkerTagged H = some doc) :
    CorrectElements egWalkerReplay G doc ∧
    ∃ order : EventId → EventId → Prop,
      ValidListOrder G order ∧ RespectsListOrder order doc ∧
      ∀ e ∈ G, RespectsListOrder order (egWalkerReplay (localHistory G e)) := by
  rw [← replay_input_permutation hp] at hrun
  exact merged_document_correct G hvalid doc hrun

end EgWalker
