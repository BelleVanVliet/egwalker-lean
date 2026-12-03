import EgWalker.Proofs.WalkInvariant.ReachablePrepareLaw

/-!
# The prepare/effect invariant holds along every real replay

`WalkInvariant graph ctx` packages the count invariant (the paper's
prepare-version invariant) with the causal-closure, provenance, and
deletion-target facts needed to propagate it. We prove:

* `closed_deletion_apply` — applying a new deletion to a correctly prepared
  state gives the counts of the version extended by that deletion (A2);
* `walkInvariant_step` — one scheduled `replayOneEvent` preserves the invariant;
* `walkInvariant_of_replay` — every successful replay of a structurally valid
  graph ends in a context satisfying it;
* `executable_replay_partial_soundness` — the observable consequences
  previously proved only under the (false-in-general) reachable laws, now
  without those hypotheses.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The strengthened invariant of reachable replay contexts.

    * `counts`: every record's prepare count is the one determined by the
      current prepare version (the paper's prepare-version invariant);
    * `hist`, `pctx`: full history, unique IDs, provenance of records and
      recorded deletions;
    * `verApplied`, `verClosed`: the prepare version consists of applied
      events and is causally closed;
    * `causal`: every recorded deletion's target is in its deleting event's
      causal past.

    It holds after every successful scheduled replay step
    (`walkInvariant_of_replay`). -/
structure WalkInvariant (graph : EventGraph) (ctx : ReplayContext) : Prop where
  counts : PrepareStateMatchesVersion ctx.merge ctx.prepareVersion
  hist : ReplayContextHasFullHistory ctx
  pctx : PrepCtx ctx.applied ctx.merge
  verApplied : ∀ y ∈ ctx.prepareVersion, y ∈ ctx.applied.map Event.id
  verClosed : ∀ d ∈ ctx.applied, d.id ∈ ctx.prepareVersion →
    ∀ x ∈ parentVersionIds graph d, x ∈ ctx.prepareVersion
  causal : ∀ r ∈ ctx.merge.deletions, ∃ d ∈ ctx.applied,
    d.id = r.deletionId ∧ r.targetId ∈ parentVersionIds graph d

theorem walkInvariant_empty (graph : EventGraph) :
    WalkInvariant graph emptyReplayContext where
  counts := emptyReplayContext_prepare_invariant
  hist := emptyReplayContext_has_full_history
  pctx :=
    { uniq := by simp [emptyReplayContext]
      prov := empty_insertion_item_provenance
      dels := by intro r hr; simp [emptyReplayContext, emptyMergeState] at hr
      uniqDel := empty_unique_recorded_deletion_ids }
  verApplied := by intro y hy; simp [emptyReplayContext] at hy
  verClosed := by intro d hd; simp [emptyReplayContext] at hd
  causal := by intro r hr; simp [emptyReplayContext, emptyMergeState] at hr

/-! ## Applying a new deletion (A2) -/

theorem expected_add_record (s s' : MergeState) (W : List EventId) (a t : EventId)
    (x : MergeItem) (hxa : x.id ≠ a) (hold : ∀ r ∈ s.deletions, r.deletionId ≠ a)
    (hs' : s'.deletions = { deletionId := a, targetId := t } :: s.deletions) :
    expectedPrepareCount s' (a :: W) x =
      expectedPrepareCount s W x +
        (if W.contains x.id then (if t = x.id then 1 else 0) else 0) := by
  have hcx : (a :: W).contains x.id = W.contains x.id := by
    rw [contains_cons_eid]; simp [hxa]
  have hcongr : s.deletions.filter (fun d =>
        (a :: W).contains d.deletionId && (d.targetId == x.id)) =
      s.deletions.filter (fun d => W.contains d.deletionId && (d.targetId == x.id)) := by
    apply List.filter_congr
    intro d hd
    rw [contains_cons_eid]
    simp [hold d hd]
  have hself : (a :: W).contains a = true := by rw [contains_cons_eid]; simp
  have hlen : (({ deletionId := a, targetId := t } :: s.deletions).filter (fun d =>
        (a :: W).contains d.deletionId && (d.targetId == x.id))).length =
      (s.deletions.filter (fun d => W.contains d.deletionId &&
        (d.targetId == x.id))).length + (if t = x.id then 1 else 0) := by
    rw [List.filter_cons, hcongr]
    by_cases htx : t = x.id
    · have hb : (t == x.id) = true := (eid_beq_iff _ _).mpr htx
      have hp : ((a :: W).contains a && (t == x.id)) = true := by rw [hself, hb]; rfl
      rw [ite_eq_left hp, List.length_cons, ite_eq_left htx]
    · have hb : (t == x.id) = false := by rw [beq_eq_decide_eid]; simp [htx]
      have hp : ¬ ((a :: W).contains a && (t == x.id)) = true := by rw [hself, hb]; simp
      rw [ite_eq_right hp, ite_eq_right htx]; rfl
  unfold expectedPrepareCount
  rw [hcx, hs', hlen]
  cases W.contains x.id
  · rfl
  · simp only [ite_true]; omega

/-- Shape of a successful new deletion. -/
theorem applyNewDeletion_shape (s s' : MergeState) (did : EventId) (idx : Nat)
    (hrun : applyNewDeletion s did idx = some s') :
    ∃ it : MergeItem, it ∈ s.items ∧ it.prepareCount = 1 ∧
      s'.items = s.items.map (fun x => if x.id == it.id then
        ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem)
        else x) ∧
      s'.deletions = { deletionId := did, targetId := it.id } :: s.deletions := by
  cases hdup : (recordedDeletionTarget s did).isSome with
  | true => simp [applyNewDeletion, hdup] at hrun
  | false =>
    cases hres : resolveDeletion s.items did idx with
    | none => simp [applyNewDeletion, hdup, hres] at hrun
    | some record =>
      cases hfind : findMergeItem s.items record.targetId with
      | none => simp [applyNewDeletion, hdup, hres, hfind] at hrun
      | some item =>
        cases hcount : (item.prepareCount == 1) with
        | false =>
          simp [applyNewDeletion, hdup, hres, hfind] at hrun
          have htrue : (item.prepareCount == 1) = true := by simp [hrun.1]
          rw [hcount] at htrue
          cases htrue
        | true =>
          cases hrep : replaceMergeItem s.items
              ({ item with prepareCount := item.prepareCount + 1, effectVisible := false } : MergeItem) with
          | none =>
              simp [applyNewDeletion, hdup, hres, hfind, hrep] at hrun
          | some updated =>
              simp [applyNewDeletion, hdup, hres, hfind, hrep] at hrun
              have hout : (some { items := updated, deletions := record :: s.deletions } : Option MergeState) =
                  some s' := by
                simpa [applyNewDeletion, hdup, hres, hfind, hcount, hrep] using hrun.2
              have hid : record.deletionId = did :=
                resolved_deletion_has_requested_id s.items did idx record hres
              have htarget : item.id = record.targetId :=
                deletion_lookup_returns_requested_id s.items record.targetId item hfind
              have hmem : item ∈ s.items :=
                findMergeItem_returns_member s.items record.targetId item hfind
              have hc1 : item.prepareCount = 1 := by simpa using hcount
              have hmap : updated = s.items.map (fun x => if x.id == item.id then
                  ({ item with prepareCount := item.prepareCount + 1, effectVisible := false } : MergeItem) else x) := by
                unfold replaceMergeItem at hrep
                split at hrep
                · cases hrep; rfl
                · cases hrep
              cases hout
              refine ⟨item, hmem, hc1, hmap, ?_⟩
              cases record
              simp only at hid htarget
              rw [hid, htarget]

/-- **Deletion-application law (A2).** -/
theorem closed_deletion_apply (done : EventGraph) (prepared merged : MergeState)
    (W : List EventId) (next : Event) (idx : Nat)
    (hop : next.op = .delete idx) (hc : PrepCtx done prepared)
    (hfresh : ∀ prior ∈ done, prior.id ≠ next.id)
    (hmatch : PrepareStateMatchesVersion prepared W)
    (hrun : applyNewEvent prepared next = some merged) :
    PrepareStateMatchesVersion merged (next.id :: W) ∧
      (∃ t, merged.deletions =
        { deletionId := next.id, targetId := t } :: prepared.deletions ∧ t ∈ W) ∧
      (∀ y ∈ merged.items, ∃ x ∈ prepared.items, x.id = y.id) := by
  have hrun' : applyNewDeletion prepared next.id idx = some merged := by
    simpa [applyNewEvent, hop] using hrun
  obtain ⟨it, hitmem, hc1, hitems, hdels⟩ :=
    applyNewDeletion_shape prepared merged next.id idx hrun'
  have hxne : ∀ x ∈ prepared.items, x.id ≠ next.id := by
    intro x hx heq
    obtain ⟨f, hf', hfid, _⟩ := hc.prov x hx
    exact hfresh f hf' (hfid.trans heq)
  have hold : ∀ r ∈ prepared.deletions, r.deletionId ≠ next.id := by
    intro r hr heq
    obtain ⟨d, hd, hdid, _⟩ := hc.dels r hr
    exact hfresh d hd (hdid.trans heq)
  have hcountIt := hmatch it hitmem
  have hWt : W.contains it.id = true := by
    cases h : W.contains it.id
    · unfold expectedPrepareCount at hcountIt; rw [h] at hcountIt; simp at hcountIt; omega
    · rfl
  refine ⟨?_, ⟨it.id, hdels, (contains_eq_true_iff _ _).mp hWt⟩, ?_⟩
  · intro y hy
    rw [hitems] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    subst hxy
    cases h : x.id == it.id
    · have hne : ¬ it.id = x.id := by
        intro heq; rw [(eid_beq_iff _ _).mpr heq.symm] at h; cases h
      simp only [Bool.false_eq_true, ite_false]
      rw [expected_add_record prepared merged W next.id it.id x (hxne x hx) hold hdels]
      simp only [hne, ite_false]
      split <;> simp [hmatch x hx]
    · simp only [ite_true]
      show it.prepareCount + 1 = expectedPrepareCount merged (next.id :: W) it
      rw [expected_add_record prepared merged W next.id it.id it (hxne it hitmem) hold
        hdels, hWt, ite_eq_left rfl, ite_eq_left rfl]
      omega
  · intro y hy
    rw [hitems] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    refine ⟨x, hx, ?_⟩
    rw [← hxy]
    cases h : x.id == it.id
    · simp
    · simp only [ite_true]; exact ((eid_beq_iff _ _).mp h)

/-! ## One scheduled step preserves the invariant -/

theorem walkInvariant_step (graph schedule done future : EventGraph) (next : Event)
    (ctx ctx' : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hsplit : schedule = done ++ next :: future)
    (happlied : ctx.applied = done)
    (hinv : WalkInvariant graph ctx)
    (hstep : replayOneEvent graph ctx next = some ctx') :
    WalkInvariant graph ctx' ∧
      PrepareStateMatchesVersion ctx'.merge ctx'.prepareVersion := by
  obtain ⟨prepared, hprep, happ, hrecs⟩ :=
    replayOneEvent_preparation_preserves_deletion_records graph ctx ctx' next hstep
  have happ' := replayOneEvent_applied_exact graph ctx ctx' next hstep
  have hver' := replayOneEvent_version_exact graph ctx ctx' next hstep
  have hfresh : ∀ prior ∈ ctx.applied, prior.id ≠ next.id := by
    intro prior hprior
    rw [happlied] at hprior
    exact topo_fresh_at_prefix graph schedule done future next
      hsched hsplit prior hprior
  have hchange : changePrepareVersion ctx.merge done ctx.prepareVersion
      (parentVersionIds graph next) = some prepared := by
    rw [← topo_prepare_eq_change graph schedule done future next
      ctx.merge ctx.prepareVersion hvalid hsched hsplit, ← happlied]
    exact hprep
  have hpc : PrepCtx done ctx.merge := happlied ▸ hinv.pctx
  obtain ⟨hprepared, hshape⟩ := closed_prepare_count_law graph schedule done future
    next ctx.merge prepared ctx.prepareVersion hvalid hsched hsplit hpc hinv.counts
    (happlied ▸ hinv.verApplied) (happlied ▸ hinv.verClosed)
    (happlied ▸ hinv.causal) hchange
  have hpcPrep : PrepCtx done prepared := hpc.of_sameShape hshape
  have hhistPrep : DeletionIdsInHistory ctx.applied prepared :=
    prepareForEvent_preserves_deletion_history graph ctx.applied ctx.merge prepared
      ctx.prepareVersion next hinv.hist.2 hprep
  have hprovPrep := prepareForEvent_preserves_provenance_and_targets ctx.merge prepared
    graph ctx.applied ctx.prepareVersion next hinv.hist.1.1 hinv.hist.1.2 hprep
  -- counts after the new edit
  have hmergedCounts : PrepareStateMatchesVersion ctx'.merge
      (next.id :: parentVersionIds graph next) := by
    cases hop : next.op with
    | insert index value =>
        exact fresh_insertion_application_preserves_prepare_counts ctx.applied prepared
          ctx'.merge (parentVersionIds graph next) next index value
          hprovPrep.1 hprovPrep.2 hhistPrep hfresh hprepared hop happ
    | delete index =>
        exact (closed_deletion_apply done prepared ctx'.merge _ next index hop hpcPrep
          (happlied ▸ hfresh) hprepared happ).1
  -- full history via readiness
  have hready : ReplayInsertionReady graph ctx next :=
    replayInsertionReady_from_history_and_counts graph ctx next hinv.hist.2 hfresh
      (fun index value cand _ hcand => by
        rw [hprep] at hcand; cases hcand; exact hprepared)
  have hhist' := replayOneEvent_preserves_full_history_if_ready graph ctx ctx' next
    hinv.hist hready hstep
  -- schedule facts
  have hnodupSched := topo_unique_ids graph schedule hsched
  have hnodup' : ((done ++ [next]).map Event.id).Nodup := by
    rw [hsplit] at hnodupSched
    have : List.Sublist (done ++ [next]) (done ++ next :: future) := by
      apply List.Sublist.append_left
      exact List.singleton_sublist.mpr (List.mem_cons_self ..)
    exact hnodupSched.sublist (this.map Event.id)
  have hingraph : ∀ d ∈ done ++ [next], d ∈ graph := by
    intro d hd
    apply topo_only_input graph schedule d hsched
    rw [hsplit]
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ h
    · simp at h; subst h; simp
  have hWdone : ∀ y ∈ parentVersionIds graph next, y ∈ done.map Event.id := by
    have hall := topo_parentVersion_available graph schedule done
      future next hvalid hsched hsplit
    intro y hy
    obtain ⟨earlier, hearlier, hbeq⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    exact List.mem_map.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mp hbeq⟩
  -- deletion log of the new state
  have hdelsNew : (ctx'.merge.deletions = prepared.deletions) ∨
      (∃ idx t, next.op = .delete idx ∧ ctx'.merge.deletions =
        { deletionId := next.id, targetId := t } :: prepared.deletions ∧
        t ∈ parentVersionIds graph next) := by
    cases hop : next.op with
    | insert index value =>
        left
        have : applyNewInsertion prepared next.id index value = some ctx'.merge := by
          simpa [applyNewEvent, hop] using happ
        exact applyNewInsertion_preserves_records prepared ctx'.merge next.id index value this
    | delete index =>
        right
        obtain ⟨_, ⟨t, ht, htW⟩, _⟩ := closed_deletion_apply done prepared ctx'.merge _
          next index hop hpcPrep (happlied ▸ hfresh) hprepared happ
        exact ⟨index, t, rfl, ht, htW⟩
  refine ⟨?_, by rw [hver']; exact hmergedCounts⟩
  refine
    { counts := by rw [hver']; exact hmergedCounts
      hist := hhist'
      pctx := ?_
      verApplied := ?_
      verClosed := ?_
      causal := ?_ }
  · rw [happ']
    refine
      { uniq := by rw [happlied]; exact hnodup'
        prov := by rw [← happ']; exact hhist'.1.1
        dels := ?_
        uniqDel := unique_recorded_ids_replay_one_event graph ctx ctx' next
          hinv.pctx.uniqDel hstep }
    intro r hr
    rcases hdelsNew with h | ⟨idx, t, hop, h, _⟩
    · rw [h, hrecs] at hr
      obtain ⟨d, hd, hdid, hdop⟩ := hinv.pctx.dels r hr
      exact ⟨d, List.mem_append_left _ hd, hdid, hdop⟩
    · rw [h] at hr
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr; exact ⟨next, by simp, rfl, idx, hop⟩
      · rw [hrecs] at hr
        obtain ⟨d, hd, hdid, hdop⟩ := hinv.pctx.dels r hr
        exact ⟨d, List.mem_append_left _ hd, hdid, hdop⟩
  · intro y hy
    rw [hver'] at hy
    rw [happ', happlied]
    rcases List.mem_cons.mp hy with h | h
    · subst h; simp
    · exact List.mem_map.mpr (by
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (hWdone y h)
        exact ⟨e, List.mem_append_left _ he, heq⟩)
  · intro d hd hdid x hx
    rw [hver'] at hdid ⊢
    rw [happ', happlied] at hd
    rcases List.mem_append.mp hd with hdDone | hdNext
    · have hne : d.id ≠ next.id := topo_fresh_at_prefix graph schedule
        done future next hsched hsplit d hdDone
      rcases List.mem_cons.mp hdid with h | h
      · exact absurd h hne
      · exact List.mem_cons_of_mem _ (causalClosureIds_trans graph hvalid.2.1
          next.parents d (hingraph d (List.mem_append_left _ hdDone)) h x hx)
    · simp at hdNext; subst hdNext
      exact List.mem_cons_of_mem _ hx
  · intro r hr
    rw [happ', happlied]
    rcases hdelsNew with h | ⟨idx, t, _, h, htW⟩
    · rw [h, hrecs] at hr
      obtain ⟨d, hd, hdid, ht⟩ := hinv.causal r hr
      exact ⟨d, by rw [← happlied]; exact List.mem_append_left _ hd, hdid, ht⟩
    · rw [h] at hr
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr; exact ⟨next, by simp, rfl, htW⟩
      · rw [hrecs] at hr
        obtain ⟨d, hd, hdid, ht⟩ := hinv.causal r hr
        exact ⟨d, by rw [← happlied]; exact List.mem_append_left _ hd, hdid, ht⟩

/-! ## Whole replays -/

theorem walkInvariant_segment (graph schedule : EventGraph)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule) :
    ∀ (rest done : EventGraph) (ctx finish : ReplayContext),
      schedule = done ++ rest → ctx.applied = done →
      WalkInvariant graph ctx →
      rest.foldlM (replayOneEvent graph) ctx = some finish →
      WalkInvariant graph finish := by
  intro rest
  induction rest with
  | nil =>
      intro done ctx finish _ _ hinv hrun
      simp only [List.foldlM_nil] at hrun
      cases hrun; exact hinv
  | cons next rest ih =>
      intro done ctx finish hsplit happlied hinv hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph ctx next with
      | none => simp [hstep] at hrun
      | some ctx' =>
          rw [hstep] at hrun
          change rest.foldlM (replayOneEvent graph) ctx' = some finish at hrun
          have h := walkInvariant_step graph schedule done rest next ctx ctx' hvalid
            hsched hsplit happlied hinv hstep
          apply ih (done ++ [next]) ctx' finish (by rw [hsplit]; simp)
            (by rw [replayOneEvent_applied_exact graph ctx ctx' next hstep, happlied])
            h.1 hrun

/-- **Unconditional prepare-state invariant (A).** Every successful replay of a
    structurally valid graph ends in a context satisfying `WalkInvariant`. -/
theorem walkInvariant_of_replay (graph schedule : EventGraph) (finish : ReplayContext)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hrun : schedule.foldlM (replayOneEvent graph) emptyReplayContext = some finish) :
    WalkInvariant graph finish :=
  walkInvariant_segment graph schedule hvalid hsched schedule [] emptyReplayContext
    finish (by simp) rfl (walkInvariant_empty graph) hrun

/-- The corrected reachable prepare law holds for every real scheduled context
    satisfying `WalkInvariant`. -/
theorem walk_prepare_count_law (graph schedule done future : EventGraph)
    (next : Event) (ctx : ReplayContext) (prepared : MergeState)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hsplit : schedule = done ++ next :: future)
    (happlied : ctx.applied = done) (hinv : WalkInvariant graph ctx)
    (hprep : prepareForEvent ctx.merge graph ctx.applied ctx.prepareVersion next =
      some prepared) :
    PrepareStateMatchesVersion prepared (parentVersionIds graph next) := by
  have hchange : changePrepareVersion ctx.merge done ctx.prepareVersion
      (parentVersionIds graph next) = some prepared := by
    rw [← topo_prepare_eq_change graph schedule done future next
      ctx.merge ctx.prepareVersion hvalid hsched hsplit, ← happlied]
    exact hprep
  exact (closed_prepare_count_law graph schedule done future next ctx.merge prepared
    ctx.prepareVersion hvalid hsched hsplit (happlied ▸ hinv.pctx) hinv.counts
    (happlied ▸ hinv.verApplied) (happlied ▸ hinv.verClosed)
    (happlied ▸ hinv.causal) hchange).1

/-- Observable partial soundness of the real executable, with no unproved
    law hypotheses: output IDs are unique, each output character was inserted
    by an event of the graph, and plain/tagged outputs agree. -/
theorem executable_replay_partial_soundness
    (graph : EventGraph) (doc : TaggedDocument)
    (hvalid : StructurallyValid graph)
    (hreplay : replayEgWalkerTagged graph = some doc) :
    (doc.map Prod.fst).Nodup ∧
    TaggedOutputHasInsertionOrigins graph doc ∧
    replayEgWalker graph = some (doc.map Prod.snd) := by
  obtain ⟨schedule, result, hschedule, hrun, happlied, _, hdoc⟩ :=
    replayEgWalkerTagged_has_execution graph doc hreplay
  have htopo := topoOrder_of_schedule graph schedule hschedule
  have hinv := walkInvariant_of_replay graph schedule result hvalid htopo hrun
  refine ⟨replayEgWalkerTagged_unique_ids graph doc hreplay, ?_,
    replayEgWalkerTagged_agrees_with_plain graph doc hreplay⟩
  intro id c hmem
  have htag : (id, c) ∈ effectTaggedDocument result.merge.items := by
    rw [hdoc]; exact hmem
  obtain ⟨item, hitem, hid, _, _⟩ :=
    effectTaggedDocument_member_origin result.merge.items id c htag
  obtain ⟨event, hevApplied, heid, index, value, hop⟩ := hinv.hist.1.1 item hitem
  have hevSchedule : event ∈ schedule := by rw [← happlied]; exact hevApplied
  exact ⟨event, topo_only_input graph schedule event
      htopo hevSchedule, heid.trans hid, index, value, hop⟩

end EgWalker
