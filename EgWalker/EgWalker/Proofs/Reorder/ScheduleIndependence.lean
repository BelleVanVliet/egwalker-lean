import EgWalker.Proofs.WalkInvariant.ReplaySuccess

/-!
# Schedule independence, part 1: the step depends only on the state's class

Two replay contexts are *equivalent* when their record lists agree in every
field except `prepareCount`, their deletion logs contain the same records, and
they have applied the same events.

* `prepared_normal_form`: at any position of a walk along a topological order,
  preparation yields exactly the current records with each count replaced by
  its expected value for the target version. So the prepared state is a
  function of the equivalence class.
* `replayOneEvent_equiv`: equivalent reachable contexts step, on the same
  event, to equivalent contexts.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- Every field of a record except its prepare count. -/
def itemCore (x : MergeItem) :
    EventId × Char × Bool × Option EventId × Option EventId :=
  (x.id, x.value, x.effectVisible, x.originLeft, x.rightParent)

theorem mergeItem_ext_core (x y : MergeItem) (hc : itemCore x = itemCore y)
    (hp : x.prepareCount = y.prepareCount) : x = y := by
  cases x; cases y
  simp only [itemCore, Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  simp only at hp
  subst h1 h2 h3 h4 h5 hp
  rfl

/-! ## Prepare steps keep the core list -/

theorem map_replace_core (items : MergeItems) (hu : UniqueMergeIds items)
    (it : MergeItem) (hit : it ∈ items) (c : Nat) :
    (items.map (fun x => if x.id == it.id then { it with prepareCount := c } else x)).map
        itemCore = items.map itemCore := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]
  cases hb : x.id == it.id
  · simp
  · simp only [ite_true]
    have : x = it := nodup_map_inj MergeItem.id items hu x hx it hit ((eid_beq_iff _ _).mp hb)
    subst this; rfl

theorem prepFold_core (f : MergeState → Event → Option MergeState)
    (hf : ∀ s s' e, f s e = some s' → ∃ it ∈ s.items, ∃ c, s'.items = s.items.map
      (fun x => if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions) :
    ∀ (L : EventGraph) (s s' : MergeState), L.foldlM f s = some s' →
      UniqueMergeIds s.items →
      s'.items.map itemCore = s.items.map itemCore ∧ UniqueMergeIds s'.items := by
  intro L
  induction L with
  | nil =>
      intro s s' h hu
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨rfl, hu⟩
  | cons e rest ih =>
      intro s s' h hu
      simp only [List.foldlM_cons] at h
      cases hstep : f s e with
      | none => simp [hstep] at h
      | some s₁ =>
          rw [hstep] at h
          obtain ⟨it, hit, c, hitems, _⟩ := hf s s₁ e hstep
          have hu₁ : UniqueMergeIds s₁.items := by
            rw [hitems]; exact map_replace_unique s.items hu it c
          obtain ⟨h1, h2⟩ := ih s₁ s' h hu₁
          refine ⟨h1.trans ?_, h2⟩
          rw [hitems]; exact map_replace_core s.items hu it hit c

theorem prepare_core (s s' : MergeState) (graph applied : EventGraph)
    (V : List EventId) (next : Event) (hu : UniqueMergeIds s.items)
    (hrun : prepareForEvent s graph applied V next = some s') :
    s'.items.map itemCore = s.items.map itemCore := by
  unfold prepareForEvent at hrun
  dsimp only at hrun
  split at hrun
  · unfold changePrepareVersion at hrun
    cases hret : (eventsToRetreat applied V (parentVersionIds graph next)).foldlM
        (fun current event => retreatAppliedEvent current event) s with
    | none => simp [hret] at hrun
    | some s₁ =>
        simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
        obtain ⟨p₁, u₁⟩ := prepFold_core retreatAppliedEvent retreatAppliedEvent_map_form
          _ s s₁ hret hu
        exact (prepFold_core advanceAppliedEvent advanceAppliedEvent_map_form
          _ s₁ s' hrun u₁).1.trans p₁
  · cases hrun

/-! ## Normal form of the prepared state -/

/-- Expected counts depend only on the record ID. -/
def expectedCountOf (dels : List RecordedDeletion) (V : List EventId) (id : EventId) : Nat :=
  if V.contains id then
    1 + (dels.filter (fun d => V.contains d.deletionId && (d.targetId == id))).length
  else 0

theorem expectedPrepareCount_eq (s : MergeState) (V : List EventId) (x : MergeItem) :
    expectedPrepareCount s V x = expectedCountOf s.deletions V x.id := rfl

/-- Records with counts reset for version `V`. -/
def normalizeItems (items : MergeItems) (dels : List RecordedDeletion)
    (V : List EventId) : MergeItems :=
  items.map (fun x => { x with prepareCount := expectedCountOf dels V x.id })

theorem list_eq_of_core_count (l₁ l₂ : MergeItems)
    (hc : l₁.map itemCore = l₂.map itemCore)
    (hp : l₁.map MergeItem.prepareCount = l₂.map MergeItem.prepareCount) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hc
  | cons x r ih =>
      cases l₂ with
      | nil => simp at hc
      | cons y r' =>
          simp only [List.map_cons, List.cons.injEq] at hc hp
          rw [mergeItem_ext_core x y hc.1 hp.1, ih r' hc.2 hp.2]

/-- **Normal form.** A correctly prepared state is the current record list
    with counts reset to their expected values. -/
theorem prepared_normal_form (s prepared : MergeState) (V : List EventId)
    (hcore : prepared.items.map itemCore = s.items.map itemCore)
    (hdel : prepared.deletions = s.deletions)
    (hmatch : PrepareStateMatchesVersion prepared V) :
    prepared.items = normalizeItems s.items s.deletions V := by
  apply list_eq_of_core_count
  · rw [hcore]; unfold normalizeItems; rw [List.map_map]
    apply List.map_congr_left; intro x _; rfl
  · have h1 : prepared.items.map MergeItem.prepareCount =
        (prepared.items.map itemCore).map (fun c => expectedCountOf s.deletions V c.1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp, itemCore]
      rw [hmatch x hx, expectedPrepareCount_eq, hdel]
    rw [h1, hcore]
    unfold normalizeItems
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro x _; rfl

/-! ## Expected counts depend on the deletion log only as a set -/

theorem dels_perm (d₁ d₂ : List RecordedDeletion)
    (h₁ : (d₁.map RecordedDeletion.deletionId).Nodup)
    (h₂ : (d₂.map RecordedDeletion.deletionId).Nodup)
    (hs : ∀ r, r ∈ d₁ ↔ r ∈ d₂) : d₁.Perm d₂ :=
  (List.perm_ext_iff_of_nodup (nodup_of_map _ _ h₁) (nodup_of_map _ _ h₂)).mpr hs

theorem normalizeItems_dels_congr (items : MergeItems) (d₁ d₂ : List RecordedDeletion)
    (V : List EventId) (h : d₁.Perm d₂) :
    normalizeItems items d₁ V = normalizeItems items d₂ V := by
  unfold normalizeItems expectedCountOf
  apply List.map_congr_left
  intro x _
  rw [filter_length_perm d₁ d₂ h]

/-! ## Applying an edit depends on the deletion log only as a set -/

theorem applyNewInsertion_dels (s : MergeState) (D : List RecordedDeletion) (id : EventId)
    (idx : Nat) (v : Char) :
    applyNewInsertion { s with deletions := D } id idx v =
      (applyNewInsertion s id idx v).map (fun r => { r with deletions := D }) := by
  unfold applyNewInsertion
  simp only
  cases (findMergeItem s.items id).isSome <;> simp
  cases prepareGapIndex s.items idx <;> simp

/-- A successful edit had a valid index in the prepare view. -/
theorem apply_index_valid (p m : MergeState) (e : Event)
    (h : applyNewEvent p e = some m) :
    match e.op with
    | .insert index _ => index ≤ (prepareTaggedDocument p.items).length
    | .delete index => index < (prepareTaggedDocument p.items).length := by
  have hlen : (prepareTaggedDocument p.items).length =
      (p.items.filter visibleInPrepare).length := by
    unfold prepareTaggedDocument; rw [List.length_map]
  cases hop : e.op with
  | insert index value =>
      simp only
      have h' : applyNewInsertion p e.id index value = some m := by
        simpa [applyNewEvent, hop] using h
      obtain ⟨gap, _, hgap, _⟩ := applyNewInsertion_full_shape p m e.id index value h'
      have := prepareGapIndex_spec p.items index gap hgap
      rw [hlen, ← this.2]
      exact (List.Sublist.filter _ (List.take_sublist _ _)).length_le
  | delete index =>
      simp only
      have h' : applyNewDeletion p e.id index = some m := by
        simpa [applyNewEvent, hop] using h
      have ht := applyNewDeletion_records_prepare_target p e.id index m h'
      obtain ⟨it, _, _, _, hdels⟩ := applyNewDeletion_shape p m e.id index h'
      have hhead : recordedDeletionTarget m e.id = some it.id := by
        unfold recordedDeletionTarget
        rw [hdels, List.find?_cons, (eid_beq_iff _ _).mpr rfl]; rfl
      rw [hhead] at ht
      unfold insertionAtPrepareIndex at ht
      rw [hlen]
      rcases Nat.lt_or_ge index (p.items.filter visibleInPrepare).length with hl | hl
      · exact hl
      · rw [List.getElem?_eq_none hl] at ht; cases ht

/-! ## Equivalent contexts -/

/-- Contexts that agree except in prepare counts, deletion-log order, applied order
    and version representation. -/
structure CtxEquiv (c₁ c₂ : ReplayContext) : Prop where
  items : c₁.merge.items.map itemCore = c₂.merge.items.map itemCore
  dels : ∀ r, r ∈ c₁.merge.deletions ↔ r ∈ c₂.merge.deletions
  applied : ∀ x, x ∈ c₁.applied ↔ x ∈ c₂.applied

theorem normalizeItems_core (items : MergeItems) (D : List RecordedDeletion) (V : List EventId) :
    (normalizeItems items D V).map itemCore = items.map itemCore := by
  unfold normalizeItems; rw [List.map_map]; apply List.map_congr_left; intro _ _; rfl

theorem normalizeItems_congr (l₁ l₂ : MergeItems) (D : List RecordedDeletion) (V : List EventId)
    (h : l₁.map itemCore = l₂.map itemCore) :
    normalizeItems l₁ D V = normalizeItems l₂ D V := by
  apply list_eq_of_core_count
  · rw [normalizeItems_core, normalizeItems_core, h]
  · have hid : l₁.map MergeItem.id = l₂.map MergeItem.id := by
      have := congrArg (List.map (fun c => c.1)) h
      rw [List.map_map, List.map_map] at this; exact this
    unfold normalizeItems
    rw [List.map_map, List.map_map]
    have e1 : (MergeItem.prepareCount ∘ fun x : MergeItem =>
        { x with prepareCount := expectedCountOf D V x.id }) =
        (fun i => expectedCountOf D V i) ∘ MergeItem.id := rfl
    rw [e1, ← List.map_map, ← List.map_map, hid]

/-- The prepared state at a walk position, in normal form. -/
theorem walk_prepared_normal (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (prepared : MergeState) (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hp : prepareForEvent ctx.merge G ctx.applied ctx.prepareVersion e = some prepared) :
    prepared.items = normalizeItems ctx.merge.items ctx.merge.deletions (parentVersionIds G e) ∧
      prepared.deletions = ctx.merge.deletions := by
  obtain ⟨hinv, _, happlied⟩ := walk_prefix_invariants G s hvalid ht pre [] (e :: post)
    emptyReplayContext ctx (by rw [hs]; simp) rfl (walkInvariant_empty G) effectInv_empty hr
  simp only [List.nil_append] at happlied
  have hu := unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hchange : changePrepareVersion ctx.merge pre ctx.prepareVersion
      (parentVersionIds G e) = some prepared := by
    rw [← topo_prepare_eq_change G s pre post e ctx.merge ctx.prepareVersion hvalid ht hs,
      ← happlied]
    exact hp
  have hmatch := (closed_prepare_count_law G s pre post e ctx.merge prepared ctx.prepareVersion
    hvalid ht hs (happlied ▸ hinv.pctx) hinv.counts (happlied ▸ hinv.verApplied)
    (happlied ▸ hinv.verClosed) (happlied ▸ hinv.causal) hchange).1
  have hdel := prepareForEvent_same_records ctx.merge prepared G ctx.applied
    ctx.prepareVersion e hp
  exact ⟨prepared_normal_form ctx.merge prepared _
    (prepare_core ctx.merge prepared G ctx.applied ctx.prepareVersion e hu hp) hdel hmatch, hdel⟩

/-- **Step congruence.** Equivalent reachable contexts, at positions of two
    topological orders where the same event comes next, step to equivalent
    contexts. -/
theorem step_equiv (G s₁ s₂ pre₁ pre₂ post₁ post₂ : EventGraph) (e : Event)
    (c₁ c₂ c₁' : ReplayContext) (hvalid : StructurallyValid G)
    (ht₁ : TopoOrder G s₁) (ht₂ : TopoOrder G s₂)
    (hs₁ : s₁ = pre₁ ++ e :: post₁) (hs₂ : s₂ = pre₂ ++ e :: post₂)
    (hr₁ : pre₁.foldlM (replayOneEvent G) emptyReplayContext = some c₁)
    (hr₂ : pre₂.foldlM (replayOneEvent G) emptyReplayContext = some c₂)
    (heq : CtxEquiv c₁ c₂) (hstep : replayOneEvent G c₁ e = some c₁') :
    ∃ c₂', replayOneEvent G c₂ e = some c₂' ∧ CtxEquiv c₁' c₂' := by
  obtain ⟨p₁, m₁, hp₁, hm₁, hout₁⟩ := (replayOneEvent_iff_witness G c₁ c₁' e).mp hstep
  -- c₂ prepares successfully
  obtain ⟨hinv₂, _, happ₂⟩ := walk_prefix_invariants G s₂ hvalid ht₂ pre₂ [] (e :: post₂)
    emptyReplayContext c₂ (by rw [hs₂]; simp) rfl (walkInvariant_empty G) effectInv_empty hr₂
  simp only [List.nil_append] at happ₂
  have hmat₂ := materialised_prefix G s₂ hvalid ht₂ pre₂ [] (e :: post₂) emptyReplayContext c₂
    (by rw [hs₂]; simp) rfl (walkInvariant_empty G)
    (by refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hr₂
  obtain ⟨p₂, hp₂⟩ := prepare_succeeds G s₂ pre₂ post₂ e c₂.merge c₂.prepareVersion hvalid ht₂
    hs₂ (happ₂ ▸ ⟨hinv₂.pctx, hinv₂.hist.1.2, hmat₂⟩) hinv₂.counts
    (happ₂ ▸ hinv₂.verApplied) (happ₂ ▸ hinv₂.verClosed) (happ₂ ▸ hinv₂.causal)
  have hp₂' : prepareForEvent c₂.merge G c₂.applied c₂.prepareVersion e = some p₂ := by
    rw [happ₂]; exact hp₂
  obtain ⟨hn₁, hd₁⟩ := walk_prepared_normal G s₁ pre₁ post₁ e c₁ p₁ hvalid ht₁ hs₁ hr₁ hp₁
  obtain ⟨hn₂, hd₂⟩ := walk_prepared_normal G s₂ pre₂ post₂ e c₂ p₂ hvalid ht₂ hs₂ hr₂ hp₂'
  -- the prepared record lists coincide
  have hu₁ := (walk_prefix_invariants G s₁ hvalid ht₁ pre₁ [] (e :: post₁) emptyReplayContext
    c₁ (by rw [hs₁]; simp) rfl (walkInvariant_empty G) effectInv_empty hr₁).1.pctx.uniqDel
  have hperm : c₁.merge.deletions.Perm c₂.merge.deletions :=
    dels_perm _ _ hu₁ hinv₂.pctx.uniqDel heq.dels
  have hitems : p₁.items = p₂.items := by
    rw [hn₁, hn₂, normalizeItems_dels_congr _ _ _ _ hperm, normalizeItems_congr _ _ _ _ heq.items]
  have hdels : ∀ r, r ∈ p₁.deletions ↔ r ∈ p₂.deletions := by
    intro r; rw [hd₁, hd₂]; exact heq.dels r
  -- p₂ applies the edit
  have hpc₂ : PrepCtx c₂.applied p₂ :=
    (prepFacts_prepare c₂.applied G c₂.merge p₂ c₂.prepareVersion e hp₂'
      ⟨hinv₂.pctx, hinv₂.hist.1.2, hmat₂⟩).pctx
  have hup₂ : UniqueMergeIds p₂.items := by
    have hu := unique_merge_ids_fold G pre₂ emptyReplayContext c₂ empty_unique_merge_ids hr₂
    rw [hn₂]; unfold UniqueMergeIds normalizeItems at *
    rw [List.map_map]; exact hu
  have hfresh₂ : ∀ prior ∈ c₂.applied, prior.id ≠ e.id := by
    intro prior hprior; rw [happ₂] at hprior
    exact topo_fresh_at_prefix G s₂ pre₂ post₂ e ht₂ hs₂ prior hprior
  have hvalidIdx := apply_index_valid p₁ m₁ e hm₁
  rw [hitems] at hvalidIdx
  obtain ⟨m₂, hm₂⟩ := apply_succeeds c₂.applied p₂ e hpc₂ hup₂ hfresh₂ hvalidIdx
  refine ⟨{ merge := m₂, applied := c₂.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
    (replayOneEvent_iff_witness G c₂ _ e).mpr ⟨p₂, m₂, hp₂', hm₂, rfl⟩, ?_⟩
  rw [hout₁]
  -- the merged states agree
  have hp₂eq : p₂ = { p₁ with deletions := p₂.deletions } := by
    cases p₁; cases p₂; simp only at hitems ⊢; rw [hitems]
  refine ⟨?_, ?_, ?_⟩
  · cases hop : e.op with
    | insert index value =>
        have h₁ : applyNewInsertion p₁ e.id index value = some m₁ := by
          simpa [applyNewEvent, hop] using hm₁
        have h₂ : applyNewInsertion p₂ e.id index value = some m₂ := by
          simpa [applyNewEvent, hop] using hm₂
        rw [hp₂eq, applyNewInsertion_dels, h₁] at h₂
        simp only [Option.map_some, Option.some.injEq] at h₂
        simp only; rw [← h₂]
    | delete index =>
        have h₁ : applyNewDeletion p₁ e.id index = some m₁ := by
          simpa [applyNewEvent, hop] using hm₁
        have h₂ : applyNewDeletion p₂ e.id index = some m₂ := by
          simpa [applyNewEvent, hop] using hm₂
        obtain ⟨it₁, hit₁, _, hi₁, hdl₁⟩ := applyNewDeletion_shape p₁ m₁ e.id index h₁
        obtain ⟨it₂, hit₂, _, hi₂, hdl₂⟩ := applyNewDeletion_shape p₂ m₂ e.id index h₂
        have ht₁' := applyNewDeletion_records_prepare_target p₁ e.id index m₁ h₁
        have ht₂' := applyNewDeletion_records_prepare_target p₂ e.id index m₂ h₂
        have hh₁ : recordedDeletionTarget m₁ e.id = some it₁.id := by
          unfold recordedDeletionTarget; rw [hdl₁, List.find?_cons, (eid_beq_iff _ _).mpr rfl]; rfl
        have hh₂ : recordedDeletionTarget m₂ e.id = some it₂.id := by
          unfold recordedDeletionTarget; rw [hdl₂, List.find?_cons, (eid_beq_iff _ _).mpr rfl]; rfl
        rw [hh₁] at ht₁'; rw [hh₂, ← hitems] at ht₂'
        have hid : it₁.id = it₂.id := Option.some.inj (ht₁'.trans ht₂'.symm)
        rw [← hitems] at hit₂ hup₂
        have hit : it₁ = it₂ := nodup_map_inj MergeItem.id p₁.items hup₂ it₁ hit₁ it₂ hit₂ hid
        subst hit
        simp only; rw [hi₁, hi₂, hitems]
  · cases hop : e.op with
    | insert index value =>
        have h₁ : applyNewInsertion p₁ e.id index value = some m₁ := by
          simpa [applyNewEvent, hop] using hm₁
        have h₂ : applyNewInsertion p₂ e.id index value = some m₂ := by
          simpa [applyNewEvent, hop] using hm₂
        intro r
        simp only
        rw [applyNewInsertion_preserves_records p₁ m₁ _ _ _ h₁,
          applyNewInsertion_preserves_records p₂ m₂ _ _ _ h₂]
        exact hdels r
    | delete index =>
        have h₁ : applyNewDeletion p₁ e.id index = some m₁ := by
          simpa [applyNewEvent, hop] using hm₁
        have h₂ : applyNewDeletion p₂ e.id index = some m₂ := by
          simpa [applyNewEvent, hop] using hm₂
        obtain ⟨it₁, hit₁, _, _, hdl₁⟩ := applyNewDeletion_shape p₁ m₁ e.id index h₁
        obtain ⟨it₂, hit₂, _, _, hdl₂⟩ := applyNewDeletion_shape p₂ m₂ e.id index h₂
        have ht₁' := applyNewDeletion_records_prepare_target p₁ e.id index m₁ h₁
        have ht₂' := applyNewDeletion_records_prepare_target p₂ e.id index m₂ h₂
        have hh₁ : recordedDeletionTarget m₁ e.id = some it₁.id := by
          unfold recordedDeletionTarget; rw [hdl₁, List.find?_cons, (eid_beq_iff _ _).mpr rfl]; rfl
        have hh₂ : recordedDeletionTarget m₂ e.id = some it₂.id := by
          unfold recordedDeletionTarget; rw [hdl₂, List.find?_cons, (eid_beq_iff _ _).mpr rfl]; rfl
        rw [hh₁] at ht₁'; rw [hh₂, ← hitems] at ht₂'
        have hid : it₁.id = it₂.id := Option.some.inj (ht₁'.trans ht₂'.symm)
        intro r
        simp only
        rw [hdl₁, hdl₂, hid, List.mem_cons, List.mem_cons, hdels r]
  · intro x
    simp only [List.mem_append, heq.applied x]

/-- **Fold congruence.** Equivalent reachable contexts stay equivalent along a
    common continuation. -/
theorem fold_equiv (G : EventGraph) (hvalid : StructurallyValid G) :
    ∀ (L pre₁ pre₂ : EventGraph) (c₁ c₂ c₁' : ReplayContext),
      TopoOrder G (pre₁ ++ L) → TopoOrder G (pre₂ ++ L) →
      pre₁.foldlM (replayOneEvent G) emptyReplayContext = some c₁ →
      pre₂.foldlM (replayOneEvent G) emptyReplayContext = some c₂ →
      CtxEquiv c₁ c₂ → L.foldlM (replayOneEvent G) c₁ = some c₁' →
      ∃ c₂', L.foldlM (replayOneEvent G) c₂ = some c₂' ∧ CtxEquiv c₁' c₂' := by
  intro L
  induction L with
  | nil =>
      intro pre₁ pre₂ c₁ c₂ c₁' _ _ _ _ heq h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨c₂, rfl, heq⟩
  | cons e rest ih =>
      intro pre₁ pre₂ c₁ c₂ c₁' ht₁ ht₂ hr₁ hr₂ heq h
      simp only [List.foldlM_cons] at h
      cases hs : replayOneEvent G c₁ e with
      | none => simp [hs] at h
      | some d₁ =>
          rw [hs] at h
          change rest.foldlM (replayOneEvent G) d₁ = some c₁' at h
          obtain ⟨d₂, hd₂, heq'⟩ := step_equiv G _ _ pre₁ pre₂ rest rest e c₁ c₂ d₁ hvalid ht₁ ht₂
            rfl rfl hr₁ hr₂ heq hs
          have hr₁' : (pre₁ ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some d₁ := by
            rw [List.foldlM_append, hr₁]; simp [hs]
          have hr₂' : (pre₂ ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some d₂ := by
            rw [List.foldlM_append, hr₂]; simp [hd₂]
          obtain ⟨c₂', h₂, heq''⟩ := ih (pre₁ ++ [e]) (pre₂ ++ [e]) d₁ d₂ c₁'
            (by simpa using ht₁) (by simpa using ht₂) hr₁' hr₂' heq' h
          refine ⟨c₂', ?_, heq''⟩
          simp only [List.foldlM_cons, hd₂]
          exact h₂

end EgWalker
