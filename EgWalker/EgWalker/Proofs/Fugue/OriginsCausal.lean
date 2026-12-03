import EgWalker.Proofs.Spec.ConditionalSpec

/-!
# B2 groundwork: record origins are causal predecessors

Along every replay (any topological order), each record's `originLeft` and
`rightParent` lie in the executable parent version of the record's insertion
event. Since causality is acyclic, the tree interpretation of record metadata
(left child of `rightParent`, else right child of `originLeft`) is
well-founded. This is a prerequisite for the tree-traversal argument for
`InsertionSwapLaw`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- Every record's origins lie in its insertion event's parent version. -/
def OriginsCausal (G applied : EventGraph) (s : MergeState) : Prop :=
  ∀ x ∈ s.items, ∃ e ∈ applied, e.id = x.id ∧
    (∀ o, x.originLeft = some o → o ∈ parentVersionIds G e) ∧
    (∀ o, x.rightParent = some o → o ∈ parentVersionIds G e)

/-- The full shape of a successful insertion, including the new record's origins. -/
theorem applyNewInsertion_origin_shape (s s' : MergeState) (id : EventId)
    (index : Nat) (value : Char)
    (hrun : applyNewInsertion s id index value = some s') :
    ∃ (gap : Nat) (newItem : MergeItem),
      prepareGapIndex s.items index = some gap ∧
      newItem.id = id ∧
      newItem.originLeft = (if gap == 0 then none else (s.items[gap - 1]?).map MergeItem.id) ∧
      newItem.rightParent = insertionRightParent s.items gap
        (if gap == 0 then none else (s.items[gap - 1]?).map MergeItem.id) ∧
      s'.items = s.items.insertIdx (scanInsertionGap s.items newItem gap) newItem := by
  cases hdup : (findMergeItem s.items id).isSome with
  | true => simp [applyNewInsertion, hdup] at hrun
  | false =>
      cases hgap : prepareGapIndex s.items index with
      | none => simp [applyNewInsertion, hdup, hgap] at hrun
      | some gap =>
          let left : Option EventId :=
            if gap == 0 then none else (s.items[gap - 1]?).map MergeItem.id
          let right : Option EventId := insertionRightParent s.items gap left
          let newItem : MergeItem :=
            { id := id, value := value, prepareCount := 1, effectVisible := true,
              originLeft := left, rightParent := right }
          let pos := scanInsertionGap s.items newItem gap
          have hresult : some { s with items := s.items.insertIdx pos newItem } = some s' := by
            simpa [applyNewInsertion, hdup, hgap, left, right, newItem, pos] using hrun
          cases hresult
          exact ⟨gap, newItem, rfl, rfl, rfl, rfl, rfl⟩

/-- The record just before a nonzero prepare gap is prepare-visible. -/
theorem gap_left_visible (items : MergeItems) (idx gap : Nat)
    (h : prepareGapIndex items idx = some gap) (hg : gap ≠ 0) :
    ∃ y, items[gap - 1]? = some y ∧ visibleInPrepare y = true := by
  unfold prepareGapIndex at h
  by_cases h1 : idx > (items.filter visibleInPrepare).length
  · simp [h1] at h
  · rw [ite_eq_right h1] at h
    by_cases h0 : idx = 0
    · subst h0; simp at h; exact absurd h.symm hg
    · rw [ite_eq_right (by simp [h0])] at h
      cases hr : recordIndexAtPrepareIndex items (idx - 1) with
      | none => simp [hr] at h
      | some r =>
          simp [hr] at h
          subst h
          have hmem : r ∈ visIdx items := List.mem_of_getElem? hr
          unfold visIdx at hmem
          obtain ⟨_, hp⟩ := List.mem_filter.mp hmem
          simp only [Nat.add_sub_cancel]
          cases hy : items[r]? with
          | none => rw [hy] at hp; cases hp
          | some y => rw [hy] at hp; exact ⟨y, rfl, hp⟩

theorem rightParent_present (items : MergeItems) (start : Nat) (left : Option EventId)
    (o : EventId) (h : insertionRightParent items start left = some o) :
    ∃ y ∈ items, y.id = o ∧ y.prepareCount > 0 := by
  unfold insertionRightParent firstPresentAfter at h
  cases hf : (items.drop start).find? (fun item => decide (item.prepareCount > 0)) with
  | none => rw [hf] at h; cases h
  | some y =>
      rw [hf] at h
      simp only at h
      split at h
      · cases h
        refine ⟨y, List.mem_of_mem_drop (List.mem_of_find?_eq_some hf), rfl, ?_⟩
        simpa using List.find?_some hf
      · cases h

theorem count_pos_in_version (s : MergeState) (V : List EventId) (y : MergeItem)
    (hm : PrepareStateMatchesVersion s V) (hy : y ∈ s.items) (hpos : y.prepareCount > 0) :
    y.id ∈ V := by
  have := hm y hy
  unfold expectedPrepareCount at this
  cases hc : V.contains y.id
  · rw [hc] at this; simp at this; omega
  · exact (contains_eq_true_iff _ _).mp hc

/-- One step preserves `OriginsCausal`, given a correctly prepared state. -/
theorem originsCausal_step (G : EventGraph) (ctx ctx' : ReplayContext) (next : Event)
    (h : OriginsCausal G ctx.applied ctx.merge)
    (hstep : replayOneEvent G ctx next = some ctx')
    (hcount : ∀ prepared, prepareForEvent ctx.merge G ctx.applied ctx.prepareVersion next =
      some prepared → PrepareStateMatchesVersion prepared (parentVersionIds G next)) :
    OriginsCausal G ctx'.applied ctx'.merge := by
  obtain ⟨prepared, hprep, happ, _⟩ :=
    replayOneEvent_preparation_preserves_deletion_records G ctx ctx' next hstep
  rw [replayOneEvent_applied_exact G ctx ctx' next hstep]
  have hP : OriginsCausal G ctx.applied prepared := by
    apply prepare_preserves (OriginsCausal G ctx.applied) _ ctx.merge prepared G ctx.applied
      ctx.prepareVersion next hprep h
    intro s s' it c hit hitems _ hs y hy
    rw [hitems] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    subst hxy
    cases hb : x.id == it.id
    · simp only [Bool.false_eq_true, ite_false]; exact hs x hx
    · simp only [ite_true]; exact hs it hit
  have hmatch := hcount prepared hprep
  have lift : ∀ x ∈ prepared.items, ∃ e ∈ ctx.applied ++ [next], e.id = x.id ∧
      (∀ o, x.originLeft = some o → o ∈ parentVersionIds G e) ∧
      (∀ o, x.rightParent = some o → o ∈ parentVersionIds G e) := by
    intro x hx
    obtain ⟨e, he, rest⟩ := hP x hx
    exact ⟨e, List.mem_append_left _ he, rest⟩
  cases hop : next.op with
  | insert index value =>
      have h' : applyNewInsertion prepared next.id index value = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨gap, nI, hgap, hnid, hol, hrp, hitems⟩ :=
        applyNewInsertion_origin_shape prepared ctx'.merge next.id index value h'
      have hleft : ∀ o, (if gap == 0 then none else (prepared.items[gap - 1]?).map MergeItem.id) =
          some o → o ∈ parentVersionIds G next := by
        intro o ho
        by_cases hg : gap = 0
        · simp [hg] at ho
        · have hg' : (gap == 0) = false := by simp [hg]
          rw [hg'] at ho
          simp only [Bool.false_eq_true, ite_false] at ho
          obtain ⟨y, hy, hvis⟩ := gap_left_visible prepared.items index gap hgap hg
          rw [hy] at ho
          simp only [Option.map_some, Option.some.injEq] at ho
          subst ho
          apply count_pos_in_version prepared _ y hmatch (List.mem_of_getElem? hy)
          simp [visibleInPrepare] at hvis; omega
      intro y hy
      rw [hitems] at hy
      rcases mem_insertIdx_cases _ _ _ _ hy with h'' | h''
      · subst h''
        refine ⟨next, by simp, hnid.symm, ?_, ?_⟩
        · intro o ho; rw [hol] at ho; exact hleft o ho
        · intro o ho
          rw [hrp] at ho
          obtain ⟨z, hz, hzid, hzpos⟩ := rightParent_present _ _ _ o ho
          rw [← hzid]
          exact count_pos_in_version prepared _ z hmatch hz hzpos
      · exact lift y h''
  | delete index =>
      have h' : applyNewDeletion prepared next.id index = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape prepared ctx'.merge next.id index h'
      intro y hy
      rw [hitems] at hy
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      subst hxy
      cases hb : x.id == it.id
      · simp only [Bool.false_eq_true, ite_false]; exact lift x hx
      · simp only [ite_true]; exact lift it hit

/-- **Origins are causal predecessors**, along any topological order. -/
theorem originsCausal_prefix (G schedule : EventGraph) (hvalid : StructurallyValid G)
    (hsched : TopoOrder G schedule) :
    ∀ (rest done tail : EventGraph) (ctx finish : ReplayContext),
      schedule = done ++ rest ++ tail → ctx.applied = done →
      WalkInvariant G ctx → OriginsCausal G ctx.applied ctx.merge →
      rest.foldlM (replayOneEvent G) ctx = some finish →
      OriginsCausal G finish.applied finish.merge := by
  intro rest
  induction rest with
  | nil =>
      intro done tail ctx finish _ _ _ ho hrun
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hrun
      subst hrun; exact ho
  | cons next rest ih =>
      intro done tail ctx finish hsplit happlied hinv ho hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent G ctx next with
      | none => simp [hstep] at hrun
      | some ctx' =>
          rw [hstep] at hrun
          change rest.foldlM (replayOneEvent G) ctx' = some finish at hrun
          have hsplit' : schedule = done ++ next :: (rest ++ tail) := by rw [hsplit]; simp
          have hinv' := (walkInvariant_step G schedule done (rest ++ tail) next ctx ctx' hvalid
            hsched hsplit' happlied hinv hstep).1
          have ho' := originsCausal_step G ctx ctx' next ho hstep (fun p hp =>
            walk_prepare_count_law G schedule done (rest ++ tail) next ctx p hvalid hsched
              hsplit' happlied hinv hp)
          have happ' : ctx'.applied = done ++ [next] := by
            rw [replayOneEvent_applied_exact G ctx ctx' next hstep, happlied]
          exact ih (done ++ [next]) tail ctx' finish (by rw [hsplit]; simp) happ' hinv' ho' hrun

/-- For every successful replay, record origins are causal predecessors of the
    record's insertion event. -/
theorem replay_origins_causal (G : EventGraph) (hvalid : StructurallyValid G) (s : MergeState)
    (hrun : replayEgWalkerState G = some s) :
    ∀ x ∈ s.items, ∃ e ∈ G, e.id = x.id ∧
      (∀ o, x.originLeft = some o → InVersion G e.parents o) ∧
      (∀ o, x.rightParent = some o → InVersion G e.parents o) := by
  have hrun0 := hrun
  unfold replayEgWalkerState at hrun0
  cases hsch : topologicalEvents G with
  | none => simp [hsch] at hrun0
  | some sch =>
  cases hf : sch.foldlM (replayOneEvent G) emptyReplayContext with
  | none => simp [hsch, hf] at hrun0
  | some ctx =>
  simp [hsch, hf] at hrun0
  subst hrun0
  have ht := topoOrder_of_schedule G sch hsch
  have ho := originsCausal_prefix G sch hvalid ht sch [] [] emptyReplayContext ctx (by simp) rfl
    (walkInvariant_empty G) (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hf
  have happ : ctx.applied = sch := (replayFold_prefix_shape G sch ctx hf).1
  intro x hx
  obtain ⟨e, he, heid, hl, hr⟩ := ho x hx
  rw [happ] at he
  refine ⟨e, ht.sub e he, heid, ?_, ?_⟩
  · intro o h; exact (inVersion_iff_mem_closure G hvalid.2.1 _ o).mpr (hl o h)
  · intro o h; exact (inVersion_iff_mem_closure G hvalid.2.1 _ o).mpr (hr o h)

end EgWalker
