import EgWalker.Proofs.WalkInvariant.ReplayWalkInvariant

/-!
# `CorrectInsertionPosition` for the real executable

The strong list specification requires that, in the document produced by
replaying `localHistory graph e`, an insertion `e` appears at the index its
author requested. We prove this for `replayEgWalkerTagged`.

Proof outline:
1. *Bridge.* The specification's classical `InVersion`/`eventsBefore` agree
   with the executable `causalClosureIds` on graphs with valid parents.
2. *Local history.* `localHistory graph e` is structurally valid, and every
   event other than `e` is in `e`'s executable parent version. Hence the
   topological schedule of the local history ends with `e`.
3. *Effect invariant.* Along every replay, an item is effect-visible exactly
   when no recorded deletion targets it.
4. *Last step.* Before `e` is applied, every item and every recorded deletion
   is in the prepare version. So every prepare count is ≥ 1 (the CRDT scan
   stops immediately), and prepare-visibility coincides with
   effect-visibility. The new item is inserted after exactly `index`
   prepare-visible items, hence at effect index `index`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## 1. Classical versions agree with the executable closure -/

/-- The executable causal past of a frontier, in input order. -/
def causalPast (graph : EventGraph) (F : List EventId) : EventGraph :=
  graph.filter (fun x => (causalClosureIds graph F).contains x.id)

theorem mem_causalPast (graph : EventGraph) (F : List EventId) (x : Event) :
    x ∈ causalPast graph F ↔ x ∈ graph ∧ x.id ∈ causalClosureIds graph F := by
  unfold causalPast
  rw [List.mem_filter, contains_eq_true_iff]

theorem eventsBefore_eq_causalPast (graph : EventGraph) (hvp : ValidParents graph)
    (e : Event) : eventsBefore graph e = causalPast graph e.parents := by
  classical
  unfold eventsBefore causalPast
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, contains_eq_true_iff, inVersion_iff_mem_closure graph hvp]

theorem localHistory_eq (graph : EventGraph) (hvp : ValidParents graph) (e : Event) :
    localHistory graph e = e :: causalPast graph e.parents := by
  unfold localHistory
  rw [eventsBefore_eq_causalPast graph hvp]

/-! ## 2. Structure of a local history -/

theorem self_not_in_parent_closure (graph : EventGraph) (hvalid : StructurallyValid graph)
    (e : Event) (he : e ∈ graph) : e.id ∉ causalClosureIds graph e.parents := by
  intro h
  rw [← inVersion_iff_mem_closure graph hvalid.2.1] at h
  apply hvalid.2.2 e he
  rcases h with hp | ⟨tip, htip, hb⟩
  · exact HappensBefore.direct ⟨e, he, rfl, hp⟩
  · exact HappensBefore.trans hb (HappensBefore.direct ⟨e, he, rfl, htip⟩)

theorem localHistory_structurallyValid (graph : EventGraph)
    (hvalid : StructurallyValid graph) (e : Event) (he : e ∈ graph) :
    StructurallyValid (e :: causalPast graph e.parents) := by
  have hvp := hvalid.2.1
  have hsub : ∀ x ∈ e :: causalPast graph e.parents, x ∈ graph := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact he
    · exact ((mem_causalPast graph _ x).mp h).1
  refine ⟨?_, ?_, ?_⟩
  · -- unique IDs
    unfold UniqueIds
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hm
      have := ((mem_causalPast graph _ x).mp hx).2
      rw [hxid] at this
      exact self_not_in_parent_closure graph hvalid e he this
    · exact hvalid.1.sublist ((List.filter_sublist).map Event.id)
  · -- valid parents
    intro ev hev p hp
    have hpc : p ∈ causalClosureIds graph e.parents := by
      rcases List.mem_cons.mp hev with h | h
      · subst h; exact frontier_mem_causalClosureIds graph _ p hp
      · exact causalClosureIds_parent_closed graph hvp e.parents ev
          ((mem_causalPast graph _ ev).mp h).1 ((mem_causalPast graph _ ev).mp h).2 p hp
    obtain ⟨pe, hpe, hpeid⟩ := hvp ev (hsub ev hev) p hp
    refine ⟨pe, List.mem_cons_of_mem _ ((mem_causalPast graph _ pe).mpr ⟨hpe, ?_⟩), hpeid⟩
    rw [hpeid]; exact hpc
  · -- acyclic
    intro ev hev hcyc
    exact hvalid.2.2 ev (hsub ev hev)
      (happensBefore_mono _ graph hsub ev.id ev.id hcyc)

/-- Every event of the local history other than `e` is in `e`'s executable
    parent version, computed inside the local history. -/
theorem localHistory_past_in_parentVersion (graph : EventGraph)
    (hvalid : StructurallyValid graph) (e : Event) (he : e ∈ graph)
    (x : Event) (hx : x ∈ causalPast graph e.parents) :
    x.id ∈ parentVersionIds (e :: causalPast graph e.parents) e := by
  have hvp := hvalid.2.1
  have hH := localHistory_structurallyValid graph hvalid e he
  have hxin := ((mem_causalPast graph _ x).mp hx).2
  rw [← inVersion_iff_mem_closure graph hvp] at hxin
  have hcontains : ∀ ev ∈ graph, InVersion graph e.parents ev.id →
      ev ∈ e :: causalPast graph e.parents := by
    intro ev hev hin
    rw [inVersion_iff_mem_closure graph hvp] at hin
    exact List.mem_cons_of_mem _ ((mem_causalPast graph _ ev).mpr ⟨hev, hin⟩)
  have hHin : InVersion (e :: causalPast graph e.parents) e.parents x.id := by
    rcases hxin with hp | ⟨tip, htip, hb⟩
    · exact Or.inl hp
    · exact Or.inr ⟨tip, htip, happensBefore_transfer graph _ e.parents hcontains
        x.id tip hb (Or.inl htip)⟩
  unfold parentVersionIds
  exact (inVersion_iff_mem_closure _ hH.2.1 e.parents x.id).mp hHin

/-- The schedule of a local history ends with `e`. -/
theorem localHistory_schedule_last (graph : EventGraph)
    (hvalid : StructurallyValid graph) (e : Event) (he : e ∈ graph)
    (sch : EventGraph)
    (hsch : topologicalEvents (e :: causalPast graph e.parents) = some sch) :
    ∃ pre, sch = pre ++ [e] ∧ ∀ x ∈ pre, x ∈ causalPast graph e.parents := by
  let H := e :: causalPast graph e.parents
  have hH := localHistory_structurallyValid graph hvalid e he
  have hnd := topologicalEvents_unique_ids H sch hsch
  obtain ⟨sel, hsel, hselid⟩ := topologicalEvents_covers_event_id H sch e hsch
    (List.mem_cons_self ..)
  have hselH := topologicalEvents_only_input_events H sch sel hsch hsel
  have hsele : sel = e := graph_event_eq_of_id H hH.1 sel e hselH
    (List.mem_cons_self ..) hselid
  subst hsele
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hsel
  have hother : ∀ x ∈ sch, x.id ≠ sel.id → x ∈ causalPast graph sel.parents := by
    intro x hx hne
    rcases List.mem_cons.mp (topologicalEvents_only_input_events H sch x hsch hx) with h | h
    · exact absurd (h ▸ rfl) hne
    · exact h
  have hpost : post = [] := by
    cases post with
    | nil => rfl
    | cons x rest =>
        exfalso
        have hx : x ∈ sch := by rw [hsplit]; simp
        have hnd' := hnd
        rw [hsplit] at hnd'
        have hxne : x.id ≠ sel.id := by
          intro heq
          rw [List.map_append, List.map_cons, List.map_cons] at hnd'
          have := (List.nodup_append.mp hnd').2.1
          rw [List.nodup_cons] at this
          exact this.1 (heq ▸ List.mem_cons_self ..)
        have hxpv := localHistory_past_in_parentVersion graph hvalid sel he x
          (hother x hx hxne)
        have hall := topologicalEvents_parentVersion_available H sch pre (x :: rest) sel
          hH hsch hsplit
        obtain ⟨earlier, hearlier, hbeq⟩ :=
          List.any_eq_true.mp (List.all_eq_true.mp hall x.id hxpv)
        have hid : earlier.id = x.id := (eid_beq_iff _ _).mp hbeq
        rw [List.map_append, List.map_cons, List.map_cons] at hnd'
        have hdis := (List.nodup_append.mp hnd')
        exact absurd (hdis.2.2 earlier.id (List.mem_map.mpr ⟨earlier, hearlier, rfl⟩)
          x.id (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp [hid])
  subst hpost
  refine ⟨pre, hsplit, ?_⟩
  intro x hx
  apply hother x (by rw [hsplit]; exact List.mem_append_left _ hx)
  intro heq
  have hnd' := hnd
  rw [hsplit, List.map_append] at hnd'
  have hdis := List.nodup_append.mp hnd'
  exact absurd (hdis.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) sel.id (by simp)) (by simp [heq])

/-! ## 3. The effect invariant -/

/-- An item is effect-visible exactly when no recorded deletion targets it. -/
def EffectInv (s : MergeState) : Prop :=
  ∀ x ∈ s.items, (x.effectVisible = true ↔ ∀ r ∈ s.deletions, r.targetId ≠ x.id)

theorem effectInv_empty : EffectInv emptyMergeState := by
  intro x hx; simp [emptyMergeState] at hx

theorem effectInv_map_replace (s s' : MergeState) (it : MergeItem) (c : Nat)
    (hit : it ∈ s.items)
    (hitems : s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x))
    (hdel : s'.deletions = s.deletions) (h : EffectInv s) : EffectInv s' := by
  intro y hy
  rw [hitems] at hy
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
  subst hxy
  rw [hdel]
  cases hb : x.id == it.id
  · simp only [Bool.false_eq_true, ite_false]; exact h x hx
  · simp only [ite_true]; exact h it hit

theorem retreatAppliedEvent_map_form (s s' : MergeState) (e : Event)
    (hrun : retreatAppliedEvent s e = some s') :
    ∃ it ∈ s.items, ∃ c, s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions := by
  cases hop : e.op with
  | insert i v =>
      have : ∃ items, retreatInsertion s.items e.id = some items ∧
          s' = { s with items := items } := by
        unfold retreatAppliedEvent at hrun; rw [hop] at hrun
        cases h : retreatInsertion s.items e.id with
        | none => simp [h] at hrun
        | some items => simp [h] at hrun; exact ⟨items, rfl, hrun.symm⟩
      obtain ⟨items, hri, hs'⟩ := this
      cases hf : findMergeItem s.items e.id with
      | none => simp [retreatInsertion, hf] at hri
      | some it =>
          subst hs'
          exact ⟨it, mem_of_findMergeItem _ _ _ hf, 0,
            retreatInsertion_sets_count_zero s.items items e.id it hf hri, rfl⟩
  | delete i =>
      have hrun' : retreatRecordedDeletion s e.id = some s' := by
        simpa [retreatAppliedEvent, hop] using hrun
      obtain ⟨t, it, _, hfind, hitems, hdels⟩ := recordedRetreat_exact_map s s' e.id hrun'
      exact ⟨it, mem_of_findMergeItem _ _ _ hfind, _, hitems, hdels⟩

theorem advanceAppliedEvent_map_form (s s' : MergeState) (e : Event)
    (hrun : advanceAppliedEvent s e = some s') :
    ∃ it ∈ s.items, ∃ c, s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions := by
  cases hop : e.op with
  | insert i v =>
      have : ∃ items, advanceInsertion s.items e.id = some items ∧
          s' = { s with items := items } := by
        unfold advanceAppliedEvent at hrun; rw [hop] at hrun
        cases h : advanceInsertion s.items e.id with
        | none => simp [h] at hrun
        | some items => simp [h] at hrun; exact ⟨items, rfl, hrun.symm⟩
      obtain ⟨items, hai, hs'⟩ := this
      cases hf : findMergeItem s.items e.id with
      | none => simp [advanceInsertion, hf] at hai
      | some it =>
          subst hs'
          exact ⟨it, mem_of_findMergeItem _ _ _ hf, 1,
            advanceInsertion_sets_count_one s.items items e.id it hf hai, rfl⟩
  | delete i =>
      have hrun' : advanceRecordedDeletion s e.id = some s' := by
        simpa [advanceAppliedEvent, hop] using hrun
      obtain ⟨t, it, _, hfind, hitems, hdels⟩ := recordedAdvance_exact_map s s' e.id hrun'
      exact ⟨it, mem_of_findMergeItem _ _ _ hfind, _, hitems, hdels⟩

theorem effectInv_fold (f : MergeState → Event → Option MergeState)
    (hf : ∀ s s' e, f s e = some s' → ∃ it ∈ s.items, ∃ c, s'.items = s.items.map
      (fun x => if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions) :
    ∀ (L : EventGraph) (s s' : MergeState), L.foldlM f s = some s' →
      EffectInv s → EffectInv s' := by
  intro L
  induction L with
  | nil => intro s s' h hs; simp only [List.foldlM_nil] at h; cases h; exact hs
  | cons e rest ih =>
      intro s s' h hs
      simp only [List.foldlM_cons] at h
      cases hstep : f s e with
      | none => simp [hstep] at h
      | some s₁ =>
          rw [hstep] at h
          obtain ⟨it, hit, c, hitems, hdel⟩ := hf s s₁ e hstep
          exact ih s₁ s' h (effectInv_map_replace s s₁ it c hit hitems hdel hs)

theorem effectInv_prepare (s s' : MergeState) (graph applied : EventGraph)
    (V : List EventId) (next : Event)
    (hrun : prepareForEvent s graph applied V next = some s') (h : EffectInv s) :
    EffectInv s' := by
  unfold prepareForEvent at hrun
  dsimp only at hrun
  split at hrun
  · unfold changePrepareVersion at hrun
    cases hret : (eventsToRetreat applied V (parentVersionIds graph next)).foldlM
        (fun current event => retreatAppliedEvent current event) s with
    | none => simp [hret] at hrun
    | some s₁ =>
        simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
        have h₁ := effectInv_fold retreatAppliedEvent retreatAppliedEvent_map_form _ s s₁
          hret h
        exact effectInv_fold advanceAppliedEvent advanceAppliedEvent_map_form _ s₁ s'
          hrun h₁
  · cases hrun

/-- Shape of a successful new insertion, including its gap and position. -/
theorem applyNewInsertion_full_shape (s s' : MergeState) (id : EventId)
    (index : Nat) (value : Char)
    (hrun : applyNewInsertion s id index value = some s') :
    ∃ (gap : Nat) (newItem : MergeItem),
      prepareGapIndex s.items index = some gap ∧
      newItem.id = id ∧ newItem.value = value ∧ newItem.prepareCount = 1 ∧
      newItem.effectVisible = true ∧
      s'.items = s.items.insertIdx (scanInsertionGap s.items newItem gap) newItem ∧
      s'.deletions = s.deletions := by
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
          exact ⟨gap, newItem, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem effectInv_apply (applied : EventGraph) (s s' : MergeState) (next : Event)
    (hprov : InsertionItemProvenance applied s)
    (htargets : DeletionTargetsAllocated s)
    (hfresh : ∀ prior ∈ applied, prior.id ≠ next.id)
    (hrun : applyNewEvent s next = some s') (h : EffectInv s) : EffectInv s' := by
  cases hop : next.op with
  | insert index value =>
      have hrun' : applyNewInsertion s next.id index value = some s' := by
        simpa [applyNewEvent, hop] using hrun
      obtain ⟨gap, newItem, _, hid, _, _, hvis, hitems, hdel⟩ :=
        applyNewInsertion_full_shape s s' next.id index value hrun'
      intro y hy
      rw [hitems] at hy
      rw [hdel]
      rcases mem_insertIdx_cases _ _ _ _ hy with h' | h'
      · subst h'
        rw [hvis, hid]
        simp only [true_iff]
        intro r hr heq
        obtain ⟨item, hitem, hitid⟩ := htargets r hr
        obtain ⟨f, hf, hfid, _⟩ := hprov item hitem
        exact hfresh f hf (hfid.trans (hitid.trans heq))
      · exact h y h'
  | delete index =>
      have hrun' : applyNewDeletion s next.id index = some s' := by
        simpa [applyNewEvent, hop] using hrun
      obtain ⟨it, _, _, hitems, hdels⟩ := applyNewDeletion_shape s s' next.id index hrun'
      intro y hy
      rw [hitems] at hy
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      subst hxy
      rw [hdels]
      cases hb : x.id == it.id
      · simp only [Bool.false_eq_true, ite_false]
        have hne : x.id ≠ it.id := by
          intro heq; rw [(eid_beq_iff _ _).mpr heq] at hb; cases hb
        rw [h x hx]
        constructor
        · intro hall r hr
          rcases List.mem_cons.mp hr with hr | hr
          · subst hr; exact fun heq => hne heq.symm
          · exact hall r hr
        · intro hall r hr
          exact hall r (List.mem_cons_of_mem _ hr)
      · simp only [ite_true]
        constructor
        · intro hfalse; cases hfalse
        · intro hall
          exact absurd rfl (hall _ (List.mem_cons_self ..))

/-! ## Walk prefixes carry both invariants -/

theorem walk_prefix_invariants (graph schedule : EventGraph)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule) :
    ∀ (rest done tail : EventGraph) (ctx finish : ReplayContext),
      schedule = done ++ rest ++ tail → ctx.applied = done →
      WalkInvariant graph ctx → EffectInv ctx.merge →
      rest.foldlM (replayOneEvent graph) ctx = some finish →
      WalkInvariant graph finish ∧ EffectInv finish.merge ∧
        finish.applied = done ++ rest := by
  intro rest
  induction rest with
  | nil =>
      intro done tail ctx finish _ happlied hinv heff hrun
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact ⟨hinv, heff, by simp [happlied]⟩
  | cons next rest ih =>
      intro done tail ctx finish hsplit happlied hinv heff hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph ctx next with
      | none => simp [hstep] at hrun
      | some ctx' =>
          rw [hstep] at hrun
          change rest.foldlM (replayOneEvent graph) ctx' = some finish at hrun
          have hsplit' : schedule = done ++ next :: (rest ++ tail) := by
            rw [hsplit]; simp
          have hstepInv := walkInvariant_step graph schedule done (rest ++ tail) next ctx
            ctx' hvalid hsched hsplit' happlied hinv hstep
          obtain ⟨prepared, hprep, happ, _⟩ :=
            replayOneEvent_preparation_preserves_deletion_records graph ctx ctx' next hstep
          have hfresh : ∀ prior ∈ ctx.applied, prior.id ≠ next.id := by
            intro prior hprior
            rw [happlied] at hprior
            exact topo_fresh_at_prefix graph schedule done (rest ++ tail) next
              hsched hsplit' prior hprior
          have hprovPrep := prepareForEvent_preserves_provenance_and_targets ctx.merge
            prepared graph ctx.applied ctx.prepareVersion next hinv.hist.1.1
            hinv.hist.1.2 hprep
          have heff' : EffectInv ctx'.merge :=
            effectInv_apply ctx.applied prepared ctx'.merge next hprovPrep.1 hprovPrep.2
              hfresh happ (effectInv_prepare ctx.merge prepared graph ctx.applied
                ctx.prepareVersion next hprep heff)
          have happ' : ctx'.applied = done ++ [next] := by
            rw [replayOneEvent_applied_exact graph ctx ctx' next hstep, happlied]
          have := ih (done ++ [next]) tail ctx' finish (by rw [hsplit]; simp) happ'
            hstepInv.1 heff' hrun
          exact ⟨this.1, this.2.1, by rw [this.2.2]; simp⟩

/-! ## 4. Index arithmetic for the final insertion -/

/-- Record positions of prepare-visible items (as in `recordIndexAtPrepareIndex`). -/
def visIdx (l : MergeItems) : List Nat :=
  (List.range l.length).filter (fun i => match l[i]? with
    | some item => visibleInPrepare item
    | none => false)

theorem visIdx_cons (x : MergeItem) (l : MergeItems) :
    visIdx (x :: l) = (if visibleInPrepare x then [0] else []) ++ (visIdx l).map (· + 1) := by
  unfold visIdx
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have hf : ((fun i => match (x :: l)[i]? with
      | some item => visibleInPrepare item
      | none => false) ∘ Nat.succ) = (fun i => match l[i]? with
      | some item => visibleInPrepare item
      | none => false) := by
    funext i; simp
  rw [hf]
  by_cases hv : visibleInPrepare x = true
  · simp [hv]
  · simp [hv]

theorem visIdx_get (l : MergeItems) : ∀ j r, (visIdx l)[j]? = some r →
    r < l.length ∧ ((l.take (r + 1)).filter visibleInPrepare).length = j + 1 := by
  induction l with
  | nil => intro j r h; simp [visIdx] at h
  | cons x l ih =>
      intro j r h
      rw [visIdx_cons] at h
      by_cases hv : visibleInPrepare x = true
      · rw [ite_eq_left hv] at h
        cases j with
        | zero =>
            simp at h; subst h
            simp [hv]
        | succ j =>
            simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_map] at h
            cases hj : (visIdx l)[j]? with
            | none => simp [hj] at h
            | some r' =>
                simp [hj] at h; subst h
                obtain ⟨h1, h2⟩ := ih j r' hj
                refine ⟨by simp; omega, ?_⟩
                rw [List.take_succ_cons, List.filter_cons, ite_eq_left hv, List.length_cons, h2]
      · rw [ite_eq_right hv] at h
        simp only [List.nil_append, List.getElem?_map] at h
        cases hj : (visIdx l)[j]? with
        | none => simp [hj] at h
        | some r' =>
            simp [hj] at h; subst h
            obtain ⟨h1, h2⟩ := ih j r' hj
            refine ⟨by simp; omega, ?_⟩
            rw [List.take_succ_cons, List.filter_cons, ite_eq_right hv, h2]

/-- The prepare gap lies after exactly `idx` prepare-visible items. -/
theorem prepareGapIndex_spec (items : MergeItems) (idx gap : Nat)
    (h : prepareGapIndex items idx = some gap) :
    gap ≤ items.length ∧ ((items.take gap).filter visibleInPrepare).length = idx := by
  unfold prepareGapIndex at h
  by_cases h1 : idx > (items.filter visibleInPrepare).length
  · simp [h1] at h
  · rw [ite_eq_right h1] at h
    by_cases h0 : idx = 0
    · subst h0; simp at h; subst h; simp
    · have h0' : (idx == 0) = false := by simp [h0]
      rw [ite_eq_right (by simp [h0'])] at h
      cases hr : recordIndexAtPrepareIndex items (idx - 1) with
      | none => simp [hr] at h
      | some r =>
          simp [hr] at h; subst h
          have := visIdx_get items (idx - 1) r hr
          refine ⟨by omega, ?_⟩
          rw [this.2]; omega

/-- With every record present in the prepare version, the scan never moves. -/
theorem scanInsertionGap_stops (items : MergeItems) (newItem : MergeItem) (start : Nat)
    (h : ∀ x ∈ items, x.prepareCount ≠ 0) :
    scanInsertionGap items newItem start = start := by
  unfold scanInsertionGap
  cases items.length - start with
  | zero => simp [scanInsertionGap.loop]
  | succ f =>
      simp only [scanInsertionGap.loop]
      cases hget : items[start]? with
      | none => rfl
      | some other =>
          have hne := h other (List.mem_of_getElem? hget)
          simp [hne]

/-! ## 5. The theorem -/

/-- **`CorrectInsertionPosition` for the real executable.** On a structurally
    valid graph, if the executable replay of `localHistory graph e` succeeds,
    the inserted character of `e` is at its author's requested index. -/
theorem executable_correct_insertion_position (graph : EventGraph)
    (hvalid : StructurallyValid graph) (e : Event) (he : e ∈ graph)
    (doc : TaggedDocument)
    (hrun : replayEgWalkerTagged (localHistory graph e) = some doc) :
    CorrectInsertionPosition e doc := by
  intro index c hop
  rw [localHistory_eq graph hvalid.2.1] at hrun
  let H := e :: causalPast graph e.parents
  have hH := localHistory_structurallyValid graph hvalid e he
  -- unpack the executable replay
  obtain ⟨sch, result, hsch, hfold, _, _, hdoc⟩ :=
    replayEgWalkerTagged_has_execution H doc hrun
  obtain ⟨pre, hpre, hpreIn⟩ := localHistory_schedule_last graph hvalid e he sch hsch
  have htopo := topoOrder_of_schedule H sch hsch
  rw [hpre, List.foldlM_append] at hfold
  cases hctx : pre.foldlM (replayOneEvent H) emptyReplayContext with
  | none => simp [hctx] at hfold
  | some ctx =>
      rw [hctx] at hfold
      change [e].foldlM (replayOneEvent H) ctx = some result at hfold
      simp only [List.foldlM_cons, List.foldlM_nil] at hfold
      have hlast : replayOneEvent H ctx e = some result := by
        cases h : replayOneEvent H ctx e with
        | none => simp [h] at hfold
        | some r => simp [h] at hfold; rw [hfold]
      obtain ⟨hinv, heff, happlied⟩ := walk_prefix_invariants H sch hH htopo pre [] [e]
        emptyReplayContext ctx (by rw [hpre]; simp) rfl (walkInvariant_empty H)
        effectInv_empty hctx
      simp only [List.nil_append] at happlied
      obtain ⟨prepared, hprep, happ, _⟩ :=
        replayOneEvent_preparation_preserves_deletion_records H ctx result e hlast
      have hsplit : sch = pre ++ e :: [] := hpre
      -- prepared state facts
      have hchange : changePrepareVersion ctx.merge pre ctx.prepareVersion
          (parentVersionIds H e) = some prepared := by
        rw [← topo_prepare_eq_change H sch pre [] e ctx.merge
          ctx.prepareVersion hH htopo hsplit, ← happlied]
        exact hprep
      obtain ⟨hmatch, hshape⟩ := closed_prepare_count_law H sch pre [] e ctx.merge
        prepared ctx.prepareVersion hH htopo hsplit (happlied ▸ hinv.pctx) hinv.counts
        (happlied ▸ hinv.verApplied) (happlied ▸ hinv.verClosed)
        (happlied ▸ hinv.causal) hchange
      have hpc : PrepCtx pre prepared := (happlied ▸ hinv.pctx).of_sameShape hshape
      have heffP : EffectInv prepared :=
        effectInv_prepare ctx.merge prepared H ctx.applied ctx.prepareVersion e hprep heff
      let W := parentVersionIds H e
      have hpreW : ∀ x ∈ pre, W.contains x.id = true := by
        intro x hx
        exact (contains_eq_true_iff _ _).mpr
          (localHistory_past_in_parentVersion graph hvalid e he x (hpreIn x hx))
      have hitemW : ∀ x ∈ prepared.items, W.contains x.id = true := by
        intro x hx
        obtain ⟨f, hf, hfid, _⟩ := hpc.prov x hx
        rw [← hfid]; exact hpreW f hf
      have hdelW : ∀ r ∈ prepared.deletions, W.contains r.deletionId = true := by
        intro r hr
        obtain ⟨d, hd, hdid, _⟩ := hpc.dels r hr
        rw [← hdid]; exact hpreW d hd
      -- every count is at least one
      have hpos : ∀ x ∈ prepared.items, x.prepareCount ≠ 0 := by
        intro x hx
        rw [hmatch x hx]
        unfold expectedPrepareCount
        rw [hitemW x hx]
        simp
      -- prepare-visibility coincides with effect-visibility
      have hvis : ∀ x ∈ prepared.items, visibleInEffect x = visibleInPrepare x := by
        intro x hx
        apply Bool.eq_iff_iff.mpr
        unfold visibleInEffect visibleInPrepare
        rw [heffP x hx, hmatch x hx]
        unfold expectedPrepareCount
        rw [hitemW x hx]
        simp only [ite_true, beq_iff_eq]
        have hcongr : prepared.deletions.filter (fun d =>
              W.contains d.deletionId && (d.targetId == x.id)) =
            prepared.deletions.filter (fun d => d.targetId == x.id) := by
          apply List.filter_congr
          intro d hd
          rw [hdelW d hd]; rfl
        rw [hcongr]
        constructor
        · intro hall
          have : (prepared.deletions.filter (fun d => d.targetId == x.id)).length = 0 :=
            filter_length_zero_of _ _ (fun d hd => by
              rw [beq_eq_decide_eid]; simp [hall d hd])
          omega
        · intro h1 r hr heq
          have h0 : (prepared.deletions.filter (fun d => d.targetId == x.id)).length = 0 := by
            omega
          have hmem : r ∈ prepared.deletions.filter (fun d => d.targetId == x.id) :=
            List.mem_filter.mpr ⟨hr, (eid_beq_iff _ _).mpr heq⟩
          rw [List.length_eq_zero_iff] at h0
          rw [h0] at hmem
          cases hmem
      -- the insertion
      have hins : applyNewInsertion prepared e.id index c = some result.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨gap, newItem, hgap, hid, hval, _, hnewvis, hitems, _⟩ :=
        applyNewInsertion_full_shape prepared result.merge e.id index c hins
      rw [scanInsertionGap_stops prepared.items newItem gap hpos] at hitems
      obtain ⟨hgapLen, hgapCount⟩ := prepareGapIndex_spec prepared.items index gap hgap
      rw [← hdoc]
      unfold effectTaggedDocument
      rw [hitems, insertIdx_take_drop _ _ _ hgapLen, List.filter_append, List.filter_cons]
      have hnv : visibleInEffect newItem = true := hnewvis
      rw [ite_eq_left hnv]
      have htake : (prepared.items.take gap).filter visibleInEffect =
          (prepared.items.take gap).filter visibleInPrepare := by
        apply List.filter_congr
        intro x hx
        exact hvis x (List.mem_of_mem_take hx)
      rw [htake, List.map_append, List.getElem?_append_right (by simp [hgapCount])]
      simp [hgapCount, hid, hval]

end EgWalker
