import EgWalker.Proofs.Fugue.TreeOrder

/-!
# B2: the traversal invariant reduces to the insertion step

Prepare steps and deletions change only prepare counts and effect flags. The
traversal ignores both, so they preserve the record list's traversal property.
`traversalInvariant_of_step` therefore proves

  `InsertionTraversalStep → TraversalInvariant`

where `InsertionTraversalStep` (proved later as `insertionTraversalStep_holds`
in `InsertionTraversal.lean`)
says: if a reachable record list is its own traversal, it still is after one
executable insertion. This is exactly "the scan inserts at the traversal
position".

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The fields the traversal reads: ID, `originLeft`, `rightParent`. -/
def treeKey (c : Core) : EventId × Option EventId × Option EventId := (c.1, coreOL c, coreRP c)

theorem traverseC_congr (cs₁ cs₂ : List Core) (h : cs₁.map treeKey = cs₂.map treeKey) :
    ∀ f p, traverseC cs₁ f p = traverseC cs₂ f p := by
  have hl : ∀ p, leftIds cs₁ p = leftIds cs₂ p := by
    intro p
    cases p with
    | none => rfl
    | some r =>
        have key : ∀ cs : List Core, leftIds cs (some r) =
            ((cs.map treeKey).filter (fun k => k.2.2 == some r)).map (fun k => k.1) := by
          intro cs; unfold leftIds; rw [List.filter_map, List.map_map]; rfl
        rw [key, key, h]
  have hr : ∀ p, rightIds cs₁ p = rightIds cs₂ p := by
    intro p
    have key : ∀ cs : List Core, rightIds cs p =
        ((cs.map treeKey).filter (fun k => k.2.2 == none && k.2.1 == p)).map (fun k => k.1) := by
      intro cs; unfold rightIds; rw [List.filter_map, List.map_map]; rfl
    rw [key, key, h]
  intro f
  induction f with
  | zero => intro p; rfl
  | succ f ih => intro p; simp only [traverseC, hl, hr, ih]

/-- The traversal property of a record list. -/
def IsTraversal (items : MergeItems) : Prop :=
  items.map MergeItem.id = traverseC (items.map itemCore) (items.length + 1) none

theorem isTraversal_congr (l₁ l₂ : MergeItems)
    (h : (l₁.map itemCore).map treeKey = (l₂.map itemCore).map treeKey) (h₁ : IsTraversal l₁) :
    IsTraversal l₂ := by
  have hid : l₁.map MergeItem.id = l₂.map MergeItem.id := by
    have := congrArg (List.map (fun k => k.1)) h
    rw [List.map_map, List.map_map, List.map_map, List.map_map] at this
    exact this
  have hlen : l₁.length = l₂.length := by
    have := congrArg List.length hid; simpa using this
  unfold IsTraversal at *
  rw [← hid, h₁, hlen, traverseC_congr _ _ h]

/-- **The remaining obligation.** One executable insertion at a reachable
    state preserves the traversal property. -/
def InsertionTraversalStep : Prop :=
  ∀ (G s pre post : EventGraph) (e : Event) (ctx ctx' : ReplayContext),
    StructurallyValid G → TopoOrder G s → s = pre ++ e :: post →
    pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx →
    (∃ i v, e.op = .insert i v) →
    IsTraversal ctx.merge.items →
    replayOneEvent G ctx e = some ctx' → IsTraversal ctx'.merge.items

theorem deletion_step_traversal (G s pre post : EventGraph) (e : Event) (ctx ctx' : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) (j : Nat)
    (hop : e.op = .delete j) (hT : IsTraversal ctx.merge.items)
    (hstep : replayOneEvent G ctx e = some ctx') : IsTraversal ctx'.merge.items := by
  have hm := walk_step_forward G s pre post e ctx ctx' hvalid ht hs hr hstep
  have hm' : applyNewDeletion (stepState G ctx e) e.id j = some ctx'.merge := by
    simpa [applyNewEvent, hop] using hm
  obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape _ _ e.id j hm'
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have huS : UniqueMergeIds (stepState G ctx e).items := by
    unfold UniqueMergeIds stepState normalizeItems; rw [List.map_map]; exact hu
  apply isTraversal_congr ctx.merge.items _ _ hT
  rw [hitems, core_del_replace _ huS it hit]
  simp only [stepState]
  rw [core_normalize, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, treeKey, coreOL, coreRP, coreSetEff]
  split <;> rfl

/-- **`InsertionTraversalStep → TraversalInvariant`.** -/
theorem traversalInvariant_of_step (hI : InsertionTraversalStep) : TraversalInvariant := by
  intro G s c hvalid ht hr
  -- induct over the prefixes of the order
  have key : ∀ n, n ≤ s.length → ∀ c', (s.take n).foldlM (replayOneEvent G) emptyReplayContext = some c' →
      IsTraversal c'.merge.items := by
    intro n
    induction n with
    | zero =>
        intro _ c' h
        simp only [List.take_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [IsTraversal, emptyReplayContext, emptyMergeState, traverseC, sortIds, rightIds]
    | succ n ih =>
        intro hn c' h
        have hlt : n < s.length := by omega
        let e := s[n]
        have hsplit : s = s.take n ++ e :: s.drop (n + 1) := by simp [e]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.foldlM_append] at h
        cases h0 : (s.take n).foldlM (replayOneEvent G) emptyReplayContext with
        | none => rw [h0] at h; simp at h
        | some c₀ =>
            rw [h0] at h
            have hstep : replayOneEvent G c₀ e = some c' := by
              simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
                List.foldlM_nil] at h
              cases hs : replayOneEvent G c₀ e with
              | none => rw [hs] at h; simp at h
              | some x => rw [hs] at h; simp at h; rw [h]
            have hT₀ := ih (by omega) c₀ h0
            cases hop : e.op with
            | insert i v => exact hI G s _ _ e c₀ c' hvalid ht hsplit h0 ⟨i, v, hop⟩ hT₀ hstep
            | delete j => exact deletion_step_traversal G s _ _ e c₀ c' hvalid ht hsplit h0 j hop hT₀ hstep
  exact key s.length (Nat.le_refl _) c (by rw [List.take_length]; exact hr)

/-- **The strong list specification from the insertion step alone.** -/
theorem egWalker_strong_list_spec_of_insertion_step (hI : InsertionTraversalStep) :
    StrongListSpec egWalkerReplayTotal :=
  egWalker_strong_list_spec_of_traversal (traversalInvariant_of_step hI)

end EgWalker
