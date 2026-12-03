import EgWalker.Proofs.Fugue.InsertionCases

/-!
# B2 closed: `InsertionTraversalStep` holds

For a reachable state and an insertion event, the prepared record list `P`
(`stepState`) satisfies `InsSetup`:

* the tree hypotheses, via the key invariant (`keys_prefix`) and the causal
  rank (`origins_earlier`);
* the traversal property, transported from `ctx` (only counts differ);
* freshness of the new ID;
* closure of the prepare version under `originLeft` (origins are causal,
  `causalClosureIds_trans`).

`caseA` and `caseB` then give the traversal property after the step. This
proves `InsertionTraversalStep`, and with it the **unconditional** theorem
`egWalker_strong_list_spec : StrongListSpec egWalkerReplayTotal`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem mem_normalize (items : MergeItems) (D : List RecordedDeletion) (V : List EventId)
    (x : MergeItem) (hx : x ∈ normalizeItems items D V) :
    ∃ x' ∈ items, x.id = x'.id ∧ x.originLeft = x'.originLeft ∧ x.rightParent = x'.rightParent ∧
      x.prepareCount = expectedCountOf D V x'.id := by
  unfold normalizeItems at hx
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  exact ⟨x', hx', rfl, rfl, rfl, rfl⟩

theorem fresh_of_apply (s m : MergeState) (id : EventId) (idx : Nat) (v : Char)
    (h : applyNewInsertion s id idx v = some m) : id ∉ s.items.map MergeItem.id := by
  intro hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have hs : (findMergeItem s.items x.id).isSome = true := by
    unfold findMergeItem
    rw [List.find?_isSome]
    exact ⟨x, hx, (eid_beq_iff _ _).mpr rfl⟩
  simp [applyNewInsertion, hs] at h

/-- **The insertion step preserves the traversal property.** -/
theorem insertionTraversalStep_holds : InsertionTraversalStep := by
  intro G s pre post e ctx ctx' hvalid ht hs hr ⟨i, v, hop⟩ hT hstep
  have hm := walk_step_forward G s pre post e ctx ctx' hvalid ht hs hr hstep
  have hm' : applyNewInsertion (stepState G ctx e) e.id i v = some ctx'.merge := by
    simpa [applyNewEvent, hop] using hm
  have hfresh := fresh_of_apply _ _ _ _ _ hm'
  obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
  -- facts about `ctx`
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hK0 := keys_prefix G s pre post e ctx hvalid ht hs hr
  have hidx0 := origins_earlier G s pre post e ctx hvalid ht hs hr
  have ho := originsCausal_prefix G s hvalid ht pre [] (e :: post) emptyReplayContext ctx
    (by rw [hs]; simp) rfl (walkInvariant_empty G)
    (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hr
  have happ : ctx.applied = pre := (replayFold_prefix_shape G pre ctx hr).1
  -- the prepared list
  have hPdef : (stepState G ctx e).items =
      normalizeItems ctx.merge.items ctx.merge.deletions (parentVersionIds G e) := rfl
  have hnd : ((stepState G ctx e).items.map MergeItem.id).Nodup := by
    rw [hPdef]; unfold normalizeItems; rw [List.map_map]; exact hu
  have hK : KeysOK (keysOf (stepState G ctx e).items) := by rw [keysOf_stepState]; exact hK0
  have hTP : IsTraversal (stepState G ctx e).items := by
    apply isTraversal_congr ctx.merge.items _ _ hT
    rw [hPdef, core_normalize]
  generalize hP : (stepState G ctx e).items = P at hm' hgap hitems hfresh hnd hK hTP hPdef
  generalize hV : parentVersionIds G e = V at hPdef
  have hidx : ∀ x ∈ P, ∀ o, (x.originLeft = some o ∨ x.rightParent = some o) →
      posIn (s.map Event.id) o < posIn (s.map Event.id) x.id := by
    intro x hx o hor
    rw [hPdef] at hx
    obtain ⟨x', hx', hid, hol, hrp, _⟩ := mem_normalize _ _ _ x hx
    rw [hid]; rw [hol, hrp] at hor
    exact hidx0 x' hx' o hor
  have htree := treeOK_of P hnd hK (posIn (s.map Event.id)) hidx
  have hgle := (prepareGapIndex_spec _ _ _ hgap).1
  -- the prepare version is closed under `originLeft`
  have hclos : ∀ x ∈ P, x.prepareCount > 0 → ∀ w, x.originLeft = some w →
      (itemOf P w).prepareCount > 0 := by
    intro x hx hpos w hw
    have hx0 := hx
    rw [hPdef] at hx
    obtain ⟨x', hx', hid, hol, _, hcnt⟩ := mem_normalize _ _ _ x hx
    have hxV : x'.id ∈ V := by
      rw [hcnt] at hpos
      unfold expectedCountOf at hpos
      cases hc : V.contains x'.id
      · rw [hc] at hpos; simp at hpos
      · exact (contains_eq_true_iff _ _).mp hc
    obtain ⟨e', he', heid, hl, _⟩ := ho x' hx'
    rw [happ] at he'
    have he'G : e' ∈ G := ht.sub e' (by rw [hs]; exact List.mem_append_left _ he')
    have hwV : w ∈ V := by
      rw [← hV]
      apply causalClosureIds_trans G hvalid.2.1 e.parents e' he'G
      · rw [heid]; show x'.id ∈ parentVersionIds G e; rw [hV]; exact hxV
      · exact hl w (by rw [← hol]; exact hw)
    -- `w` is a record of `P`
    obtain ⟨h1, _⟩ := hK _ ((mem_keysOf _ _).mpr ⟨x, hx0, rfl⟩)
    obtain ⟨k', hk', hk'1⟩ := h1 w hw
    obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
    simp only at hk'1
    subst hk'1
    rw [itemOf_mem P hnd y hy]
    have hy0 := hy
    rw [hPdef] at hy0
    obtain ⟨y', _, hyid, _, _, hycnt⟩ := mem_normalize _ _ _ y hy0
    rw [hycnt]
    unfold expectedCountOf
    rw [show V.contains y'.id = true from (contains_eq_true_iff _ _).mpr (hyid ▸ hwV)]
    simp only [ite_true]; omega
  have htrav : P.map MergeItem.id = subT (P.map itemCore) none := by
    have := hTP
    unfold IsTraversal at this
    rw [this]; unfold subT; rw [List.length_map]
  have hlrec : (newRecord P e.id v gap).originLeft =
      if gap = 0 then none else (P[gap - 1]?).map MergeItem.id := by
    simp [newRecord, insertOrigins]
  have H : InsSetup P (rankOf P (posIn (s.map Event.id))) gap (newRecord P e.id v gap) :=
    { tree := htree, nd := hnd, trav := htrav, gle := hgle, hl := hlrec, hr := rfl,
      fresh := hfresh, clos := hclos }
  have key : (P.insertIdx (scanInsertionGap P (newRecord P e.id v gap) gap)
      (newRecord P e.id v gap)).map MergeItem.id =
      subT (itemCore (newRecord P e.id v gap) :: P.map itemCore) none := by
    cases hrp : (newRecord P e.id v gap).rightParent with
    | some p => exact caseA H p hrp
    | none => exact caseB H hrp
  -- conclude for the actual list
  unfold IsTraversal
  rw [hitems, key]
  have hd := scanInsertionGap_le P (newRecord P e.id v gap) gap hgle
  generalize scanInsertionGap P (newRecord P e.id v gap) gap = d at hd
  unfold subT
  have hlen : (P.insertIdx d (newRecord P e.id v gap)).length = P.length + 1 := by
    rw [insertIdx_take_drop P d _ hd]; simp; omega
  rw [hlen, List.length_cons, List.length_map]
  apply traverseC_perm
  · rw [insertIdx_take_drop P d _ hd, List.map_append, List.map_cons]
    refine List.Perm.trans ?_ List.perm_middle.symm
    rw [← List.map_append, List.take_append_drop]
  · show ((newRecord P e.id v gap).id :: (P.map itemCore).map (fun c => c.1)).Nodup
    rw [List.map_map]
    exact List.nodup_cons.mpr ⟨hfresh, hnd⟩

/-- **The strong list specification, unconditionally**, for the executable
    Eg-walker replay. -/
theorem egWalker_strong_list_spec : StrongListSpec egWalkerReplayTotal :=
  egWalker_strong_list_spec_of_insertion_step insertionTraversalStep_holds

end EgWalker
