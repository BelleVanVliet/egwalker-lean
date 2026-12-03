import EgWalker.Proofs.Spec.RestrictionLaw
import EgWalker.Proofs.WalkInvariant.PrepareSuccess

/-!
# Replay succeeds on valid event graphs

This module addresses the vacuity concern of the totalized interface.

* `prepare_succeeds` — at every walk position `prepareForEvent` succeeds
  (unconditional, for structurally valid graphs).
* `walk_succeeds` — assuming `RestrictionLaw`, a structurally valid graph whose
  edit indices are valid in their authors' causal versions (the paper's
  `ValidIndices`, for the totalized replay) is replayed successfully.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- The totalized executable used by the main specification theorem. Replay
    success on the relevant graphs is proved separately (`walk_succeeds`), so
    the default `[]` is never used there. -/
def egWalkerReplayTotal (graph : EventGraph) : TaggedDocument :=
  (replayEgWalkerTagged graph).getD []

/-! ## PrepFacts across prepare folds -/

theorem prepFacts_fold (applied : EventGraph) (f : MergeState → Event → Option MergeState)
    (hf : ∀ s s' e, f s e = some s' → ∃ it ∈ s.items, ∃ c, s'.items = s.items.map
      (fun x => if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions) :
    ∀ (L : EventGraph) (s s' : MergeState), L.foldlM f s = some s' →
      PrepFacts applied s → PrepFacts applied s' := by
  intro L
  induction L with
  | nil =>
      intro s s' h hs
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact hs
  | cons e rest ih =>
      intro s s' h hs
      simp only [List.foldlM_cons] at h
      cases hstep : f s e with
      | none => simp [hstep] at h
      | some s₁ =>
          rw [hstep] at h
          obtain ⟨it, _, c, hitems, hdel⟩ := hf s s₁ e hstep
          exact ih s₁ s' h (hs.step it c hitems hdel)

theorem prepFacts_prepare (applied graph : EventGraph) (s s' : MergeState)
    (V : List EventId) (next : Event)
    (hrun : prepareForEvent s graph applied V next = some s') (hs : PrepFacts applied s) :
    PrepFacts applied s' := by
  unfold prepareForEvent at hrun
  dsimp only at hrun
  split at hrun
  · unfold changePrepareVersion at hrun
    cases hret : (eventsToRetreat applied V (parentVersionIds graph next)).foldlM
        (fun current event => retreatAppliedEvent current event) s with
    | none => simp [hret] at hrun
    | some s₁ =>
        simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
        exact prepFacts_fold applied advanceAppliedEvent advanceAppliedEvent_map_form _ s₁ s'
          hrun (prepFacts_fold applied retreatAppliedEvent retreatAppliedEvent_map_form _ s s₁
            hret hs)
  · cases hrun

/-! ## Preparation succeeds at every walk position -/

theorem prepare_succeeds (graph schedule done future : EventGraph) (next : Event)
    (s : MergeState) (V : List EventId)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hsplit : schedule = done ++ next :: future)
    (hf : PrepFacts done s) (hmatch : PrepareStateMatchesVersion s V)
    (hVapplied : ∀ y ∈ V, y ∈ done.map Event.id)
    (hVclosed : ∀ d ∈ done, d.id ∈ V → ∀ x ∈ parentVersionIds graph d, x ∈ V)
    (hcausal : ∀ r ∈ s.deletions, ∃ d ∈ done, d.id = r.deletionId ∧
      r.targetId ∈ parentVersionIds graph d) :
    ∃ prepared, prepareForEvent s graph done V next = some prepared := by
  rw [topo_prepare_eq_change graph schedule done future next s V hvalid hsched
    hsplit]
  generalize hW : parentVersionIds graph next = W
  let p : Event → Bool := fun e => V.contains e.id && !(W.contains e.id)
  let q : Event → Bool := fun e => W.contains e.id && !(V.contains e.id)
  have hc := hf.pctx
  have hWdone : ∀ y ∈ W, y ∈ done.map Event.id := by
    have hall := topo_parentVersion_available graph schedule done
      future next hvalid hsched hsplit
    rw [hW] at hall
    intro y hy
    obtain ⟨earlier, hearlier, hbeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    exact List.mem_map.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mp hbeq⟩
  have hingraph : ∀ d ∈ done, d ∈ graph := by
    intro d hd
    apply topo_only_input graph schedule d hsched
    rw [hsplit]; exact List.mem_append_left _ hd
  have hWclosed : ∀ d ∈ done, d.id ∈ W → ∀ x ∈ parentVersionIds graph d, x ∈ W := by
    intro d hd hdW x hx
    rw [← hW] at hdW ⊢
    exact causalClosureIds_trans graph hvalid.2.1 next.parents d (hingraph d hd) hdW x hx
  have hnodupFilter : ∀ f : Event → Bool, ((done.filter f).map Event.id).Nodup :=
    fun f => hc.uniq.sublist ((List.filter_sublist).map Event.id)
  have hR : eventsToRetreat done V W = (done.filter p).reverse := rfl
  have hA : eventsToAdvance done V W = done.filter q := rfl
  -- deleter/target facts
  have hdeleter : ∀ r ∈ s.deletions, ∃ d₀ ∈ done, d₀.id = r.deletionId ∧
      r.targetId ∈ parentVersionIds graph d₀ := hcausal
  have hselfdel : ∀ e ∈ done, ∀ r ∈ s.deletions, r.deletionId = e.id →
      r.targetId ∈ parentVersionIds graph e := by
    intro e he r hr hrid
    obtain ⟨d₀, hd₀, hd₀id, ht⟩ := hdeleter r hr
    have : d₀ = e := event_eq_of_id_in done hc.uniq d₀ e hd₀ he (hd₀id.trans hrid)
    subst this; exact ht
  have htopo : ∀ a₁ a₂ d, done = a₁ ++ d :: a₂ → ∀ x ∈ parentVersionIds graph d,
      x ∈ a₁.map Event.id :=
    fun a₁ a₂ d h => schedule_prefix_closure graph schedule done future next hvalid hsched
      hsplit a₁ a₂ d h
  -- retreat phase succeeds
  have hRmem : ∀ e ∈ eventsToRetreat done V W, e ∈ done ∧ p e = true := by
    intro e he
    rw [hR, List.mem_reverse, List.mem_filter] at he
    exact he
  obtain ⟨s₁, hs₁⟩ := retreat_fold_succeeds done (eventsToRetreat done V W) s V
    (fun e he => (hRmem e he).1)
    (by rw [hR, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr (hnodupFilter p))
    (fun e he => by
      have := (hRmem e he).2; simp only [p, Bool.and_eq_true] at this; exact this.1)
    hf hmatch
    (by
      intro pre e post hsplitR
      have hfilt : done.filter p = post.reverse ++ e :: pre.reverse := by
        have := congrArg List.reverse hsplitR
        rw [hR, List.reverse_reverse] at this
        rw [this]; simp
      have hpe : p e = true := (hRmem e (by rw [hsplitR]; simp)).2
      simp only [p, Bool.and_eq_true, Bool.not_eq_true'] at hpe
      refine ⟨?_, ?_⟩
      · intro i v hop r hr ht
        obtain ⟨d₀, hd₀, hd₀id, htarget⟩ := hdeleter r hr
        rw [ht] at htarget
        cases hVd : V.contains r.deletionId
        · left; rfl
        · right
          have hWd : W.contains d₀.id = false := by
            cases h : W.contains d₀.id
            · rfl
            · have := hWclosed d₀ hd₀ ((contains_eq_true_iff _ _).mp h) e.id htarget
              rw [(contains_eq_true_iff _ _).mpr this] at hpe; cases hpe.2
          have hpd : p d₀ = true := by rw [← hd₀id] at hVd; simp [p, hVd, hWd]
          have hdf : d₀ ∈ done.filter p := List.mem_filter.mpr ⟨hd₀, hpd⟩
          rw [hfilt] at hdf
          rcases List.mem_append.mp hdf with hpost | hrest
          · exfalso
            obtain ⟨a₁, a₂, hdone, hea₂⟩ := filter_split_order p done post.reverse pre.reverse
              d₀ e hfilt hpost
            have h₁ := htopo a₁ a₂ d₀ hdone e.id htarget
            have hnd := hc.uniq
            rw [hdone] at hnd
            exact nodup_ids_disjoint a₁ a₂ d₀ hnd e.id h₁ (List.mem_map.mpr ⟨e, hea₂, rfl⟩)
          · rcases List.mem_cons.mp hrest with heq | hpre
            · exfalso
              exact hc.rec_ne_ins r hr e (hRmem e (by rw [hsplitR]; simp)).1 i v hop
                (by rw [← hd₀id, heq])
            · exact List.mem_map.mpr ⟨d₀, List.mem_reverse.mp hpre, hd₀id⟩
      · intro i hop r hr hrid
        have he : e ∈ done := (hRmem e (by rw [hsplitR]; simp)).1
        have ht := hselfdel e he r hr hrid
        refine ⟨(contains_eq_true_iff _ _).mpr (hVclosed e he
          ((contains_eq_true_iff _ _).mp hpe.1) _ ht), ?_⟩
        intro hm
        obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hm
        obtain ⟨s₁, s₂, hs⟩ := List.append_of_mem (List.mem_reverse.mpr hx)
        have hfilt' : done.filter p = (post.reverse ++ e :: s₁) ++ x :: s₂ := by
          rw [hfilt, hs]; simp
        obtain ⟨a₁, a₂, hdone, hxa₂⟩ := filter_split_order p done _ s₂ e x hfilt' (by simp)
        have h₁ := htopo a₁ a₂ e hdone _ ht
        have hnd := hc.uniq
        rw [hdone] at hnd
        exact nodup_ids_disjoint a₁ a₂ e hnd _ h₁ (List.mem_map.mpr ⟨x, hxa₂, hxid⟩))
  -- state after the retreat phase
  obtain ⟨hsh₁, hres₁⟩ := retreat_fold done (eventsToRetreat done V W) s s₁ V
    (fun e he => (hRmem e he).1)
    (by rw [hR, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr (hnodupFilter p))
    (fun e he => by
      have := (hRmem e he).2; simp only [p, Bool.and_eq_true] at this; exact this.1)
    hc hmatch hs₁
  let V₁ := V.filter (fun y => !(((eventsToRetreat done V W).map Event.id).contains y))
  have hm₁ : PrepareStateMatchesVersion s₁ V₁ := hres₁ V₁ (fun y => by rw [contains_filter])
  have hf₁ : PrepFacts done s₁ :=
    prepFacts_fold done retreatAppliedEvent retreatAppliedEvent_map_form _ s s₁ hs₁ hf
  have hAmem : ∀ e ∈ eventsToAdvance done V W, e ∈ done ∧ q e = true := by
    intro e he
    rw [hA, List.mem_filter] at he
    exact he
  -- advance phase succeeds
  obtain ⟨s₂, hs₂⟩ := advance_fold_succeeds done (eventsToAdvance done V W) s₁ V₁
    (fun e he => (hAmem e he).1) (by rw [hA]; exact hnodupFilter q)
    (fun e he => by
      have hq := (hAmem e he).2
      simp only [q, Bool.and_eq_true, Bool.not_eq_true'] at hq
      rw [contains_filter, hq.2]; rfl)
    hf₁ hm₁
    (by
      intro pre e post hsplitA
      have hq : q e = true := (hAmem e (by rw [hsplitA]; simp)).2
      have he : e ∈ done := (hAmem e (by rw [hsplitA]; simp)).1
      simp only [q, Bool.and_eq_true, Bool.not_eq_true'] at hq
      refine ⟨?_, ?_⟩
      · intro i v hop r hr ht
        rw [hsh₁.1] at hr
        obtain ⟨d₀, hd₀, hd₀id, htarget⟩ := hdeleter r hr
        rw [ht] at htarget
        constructor
        · cases hv : V₁.contains r.deletionId
          · rfl
          · exfalso
            rw [contains_filter, Bool.and_eq_true] at hv
            have hdV : d₀.id ∈ V := by
              rw [hd₀id]; exact (contains_eq_true_iff _ _).mp hv.1
            have heV := hVclosed d₀ hd₀ hdV e.id htarget
            rw [(contains_eq_true_iff _ _).mpr heV] at hq
            cases hq.2
        · intro hpre
          obtain ⟨d, hd, hdid⟩ := List.mem_map.mp hpre
          rw [hA] at hsplitA
          obtain ⟨a₁, a₂, hdone, hea₂⟩ := filter_split_order q done pre post d e hsplitA hd
          have hdmem : d ∈ done := by rw [hdone]; simp
          have hdd : d = d₀ := event_eq_of_id_in done hc.uniq d d₀ hdmem hd₀
            (hdid.trans hd₀id.symm)
          subst hdd
          have h₁ := htopo a₁ a₂ d hdone e.id htarget
          have hnd := hc.uniq
          rw [hdone] at hnd
          exact nodup_ids_disjoint a₁ a₂ d hnd e.id h₁ (List.mem_map.mpr ⟨e, hea₂, rfl⟩)
      · intro i hop r hr hrid
        rw [hsh₁.1] at hr
        have ht := hselfdel e he r hr hrid
        have hWt : r.targetId ∈ W := hWclosed e he ((contains_eq_true_iff _ _).mp hq.1) _ ht
        cases hVt : V.contains r.targetId
        · right
          obtain ⟨x, hx, hxid⟩ := List.mem_map.mp (hWdone _ hWt)
          have hqx : q x = true := by
            simp [q, hxid, (contains_eq_true_iff _ _).mpr hWt, hVt]
          have hxA : x ∈ done.filter q := List.mem_filter.mpr ⟨hx, hqx⟩
          rw [← hA, hsplitA] at hxA
          rcases List.mem_append.mp hxA with hpre | hrest
          · exact List.mem_map.mpr ⟨x, hpre, hxid⟩
          · exfalso
            rcases List.mem_cons.mp hrest with hxe | hpost
            · subst hxe
              exact self_not_in_parent_closure graph hvalid x (hingraph x hx)
                (by rw [hxid]; exact ht)
            · obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem hpost
              have hfilt' : done.filter q = (pre ++ e :: u₁) ++ x :: u₂ := by
                rw [← hA, hsplitA, hu]; simp
              obtain ⟨a₁, a₂, hdone, hxa₂⟩ := filter_split_order q done _ u₂ e x hfilt'
                (by simp)
              have h₁ := htopo a₁ a₂ e hdone _ ht
              have hnd := hc.uniq
              rw [hdone] at hnd
              exact nodup_ids_disjoint a₁ a₂ e hnd _ h₁ (List.mem_map.mpr ⟨x, hxa₂, hxid⟩)
        · left
          rw [contains_filter, hVt]
          cases hRt : ((eventsToRetreat done V W).map Event.id).contains r.targetId
          · rfl
          · exfalso
            obtain ⟨y, hy, hyid⟩ := (ids_contains_iff _ _).mp hRt
            have := (hRmem y hy).2
            simp only [p, Bool.and_eq_true, Bool.not_eq_true'] at this
            rw [hyid, (contains_eq_true_iff _ _).mpr hWt] at this
            cases this.2)
  refine ⟨s₂, ?_⟩
  unfold changePrepareVersion
  rw [show (eventsToRetreat done V W).foldlM
      (fun current event => retreatAppliedEvent current event) s = some s₁ from hs₁]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact hs₂

/-! ## Materialisation along the walk -/

theorem scan_loop_le (items : MergeItems) (newItem : MergeItem) (left right : Nat) :
    ∀ fuel scanIndex destination scanning,
      scanIndex ≤ items.length → destination ≤ items.length →
      scanInsertionGap.loop items newItem left right fuel scanIndex destination scanning ≤
        items.length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hd; simp [scanInsertionGap.loop]; exact hd
  | succ f ih =>
      intro scanIndex destination scanning hs hd
      simp only [scanInsertionGap.loop]
      cases hget : items[scanIndex]? with
      | none => exact hd
      | some other =>
          have hlt : scanIndex < items.length := by
            rcases Nat.lt_or_ge scanIndex items.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hget; cases hget
          simp only
          split
          · exact hd
          · split
            · exact hd
            · split
              · exact hd
              · refine ih _ _ _ ?_ ?_
                · omega
                · exact ite_le_of hd (by omega)

theorem scanInsertionGap_le (items : MergeItems) (newItem : MergeItem) (start : Nat)
    (h : start ≤ items.length) : scanInsertionGap items newItem start ≤ items.length := by
  unfold scanInsertionGap
  exact scan_loop_le items newItem _ _ _ start start false h h

theorem materialised_apply (applied : EventGraph) (s s' : MergeState) (next : Event)
    (hm : Materialised applied s)
    (hrun : applyNewEvent s next = some s') :
    Materialised (applied ++ [next]) s' := by
  cases hop : next.op with
  | insert index value =>
      have hrun' : applyNewInsertion s next.id index value = some s' := by
        simpa [applyNewEvent, hop] using hrun
      obtain ⟨gap, newItem, hgap, hid, _, _, _, hitems, hdel⟩ :=
        applyNewInsertion_full_shape s s' next.id index value hrun'
      have hle := scanInsertionGap_le s.items newItem gap (prepareGapIndex_spec _ _ _ hgap).1
      refine ⟨?_, ?_⟩
      · intro e he i v hope
        rcases List.mem_append.mp he with he | he
        · obtain ⟨x, hx, hxid⟩ := hm.1 e he i v hope
          exact ⟨x, by rw [hitems]; exact insertion_old_item_mem_insertIdx _ _ _ _ hx, hxid⟩
        · simp at he; subst he
          refine ⟨newItem, ?_, hid⟩
          rw [hitems, insertIdx_take_drop _ _ _ hle]
          simp
      · intro e he i hope
        rcases List.mem_append.mp he with he | he
        · rw [hdel]; exact hm.2 e he i hope
        · simp at he; subst he; rw [hop] at hope; cases hope
  | delete index =>
      have hrun' : applyNewDeletion s next.id index = some s' := by
        simpa [applyNewEvent, hop] using hrun
      obtain ⟨it, _, _, hitems, hdels⟩ := applyNewDeletion_shape s s' next.id index hrun'
      refine ⟨?_, ?_⟩
      · intro e he i v hope
        rcases List.mem_append.mp he with he | he
        · obtain ⟨x, hx, hxid⟩ := hm.1 e he i v hope
          refine ⟨if x.id == it.id then
              ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem)
              else x, ?_, ?_⟩
          · rw [hitems]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
          · cases hb : x.id == it.id
            · simp [hxid]
            · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb).symm.trans hxid
        · simp at he; subst he; rw [hop] at hope; cases hope
      · intro e he i hope
        rw [hdels]
        rcases List.mem_append.mp he with he | he
        · obtain ⟨r, hr, hrid⟩ := hm.2 e he i hope
          exact ⟨r, List.mem_cons_of_mem _ hr, hrid⟩
        · simp at he; subst he
          exact ⟨_, List.mem_cons_self .., rfl⟩

theorem materialised_prefix (graph schedule : EventGraph)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule) :
    ∀ (rest done tail : EventGraph) (ctx finish : ReplayContext),
      schedule = done ++ rest ++ tail → ctx.applied = done →
      WalkInvariant graph ctx → Materialised ctx.applied ctx.merge →
      rest.foldlM (replayOneEvent graph) ctx = some finish →
      Materialised finish.applied finish.merge := by
  intro rest
  induction rest with
  | nil =>
      intro done tail ctx finish _ _ _ hm hrun
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hrun
      subst hrun; exact hm
  | cons next rest ih =>
      intro done tail ctx finish hsplit happlied hinv hm hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : replayOneEvent graph ctx next with
      | none => simp [hstep] at hrun
      | some ctx' =>
          rw [hstep] at hrun
          change rest.foldlM (replayOneEvent graph) ctx' = some finish at hrun
          have hsplit' : schedule = done ++ next :: (rest ++ tail) := by rw [hsplit]; simp
          have hinv' := (walkInvariant_step graph schedule done (rest ++ tail) next ctx ctx'
            hvalid hsched hsplit' happlied hinv hstep).1
          obtain ⟨prepared, hprep, happ, _⟩ :=
            replayOneEvent_preparation_preserves_deletion_records graph ctx ctx' next hstep
          have hfp : PrepFacts ctx.applied prepared :=
            prepFacts_prepare ctx.applied graph ctx.merge prepared ctx.prepareVersion next
              hprep ⟨hinv.pctx, hinv.hist.1.2, hm⟩
          have hm' : Materialised ctx'.applied ctx'.merge := by
            rw [replayOneEvent_applied_exact graph ctx ctx' next hstep]
            exact materialised_apply ctx.applied prepared ctx'.merge next hfp.mat happ
          have happ' : ctx'.applied = done ++ [next] := by
            rw [replayOneEvent_applied_exact graph ctx ctx' next hstep, happlied]
          exact ih (done ++ [next]) tail ctx' finish (by rw [hsplit]; simp) happ' hinv' hm' hrun

/-! ## Applying a new edit succeeds when its index is valid -/

theorem visIdx_length (l : MergeItems) :
    (visIdx l).length = (l.filter visibleInPrepare).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [visIdx_cons, List.length_append, List.length_map, ih, List.filter_cons]
      by_cases hv : visibleInPrepare x = true
      · simp [hv]; omega
      · simp [hv]

theorem prepareGapIndex_some (items : MergeItems) (idx : Nat)
    (h : idx ≤ (items.filter visibleInPrepare).length) :
    ∃ gap, prepareGapIndex items idx = some gap := by
  unfold prepareGapIndex
  rw [ite_eq_right (by omega)]
  by_cases h0 : idx = 0
  · subst h0; exact ⟨0, by simp⟩
  · rw [ite_eq_right (by simp [h0])]
    have hlt : idx - 1 < (visIdx items).length := by rw [visIdx_length]; omega
    have hget : (visIdx items)[idx - 1]? = some (visIdx items)[idx - 1] :=
      List.getElem?_eq_getElem hlt
    refine ⟨(visIdx items)[idx - 1] + 1, ?_⟩
    show ((visIdx items)[idx - 1]?).map (· + 1) = _
    rw [hget]; rfl

theorem apply_succeeds (applied : EventGraph) (prepared : MergeState) (next : Event)
    (hc : PrepCtx applied prepared) (hu : UniqueMergeIds prepared.items)
    (hfresh : ∀ prior ∈ applied, prior.id ≠ next.id)
    (hidx : match next.op with
      | .insert index _ => index ≤ (prepareTaggedDocument prepared.items).length
      | .delete index => index < (prepareTaggedDocument prepared.items).length) :
    ∃ merged, applyNewEvent prepared next = some merged := by
  have hlen : (prepareTaggedDocument prepared.items).length =
      (prepared.items.filter visibleInPrepare).length := by
    unfold prepareTaggedDocument; rw [List.length_map]
  have hnoitem : findMergeItem prepared.items next.id = none := by
    unfold findMergeItem
    apply List.find?_eq_none.mpr
    intro x hx hb
    obtain ⟨f, hf, hfid, _⟩ := hc.prov x hx
    exact hfresh f hf (hfid.trans ((eid_beq_iff _ _).mp hb))
  cases hop : next.op with
  | insert index value =>
      rw [hop] at hidx
      simp only at hidx
      obtain ⟨gap, hgap⟩ := prepareGapIndex_some prepared.items index (by omega)
      cases h : applyNewEvent prepared next with
      | some m => exact ⟨m, rfl⟩
      | none =>
          exfalso
          simp [applyNewEvent, hop, applyNewInsertion, hnoitem, hgap] at h
  | delete index =>
      rw [hop] at hidx
      simp only at hidx
      have hlt : index < (prepared.items.filter visibleInPrepare).length := by omega
      let y := (prepared.items.filter visibleInPrepare)[index]
      have hy : (prepared.items.filter visibleInPrepare)[index]? = some y :=
        List.getElem?_eq_getElem hlt
      have hymem : y ∈ prepared.items.filter visibleInPrepare := List.getElem_mem hlt
      obtain ⟨hyitems, hyvis⟩ := List.mem_filter.mp hymem
      have hres : insertionAtPrepareIndex prepared.items index = some y.id := by
        unfold insertionAtPrepareIndex; rw [hy]; rfl
      have hnorec : recordedDeletionTarget prepared next.id = none := by
        unfold recordedDeletionTarget
        rw [Option.map_eq_none_iff]
        apply List.find?_eq_none.mpr
        intro r hr hb
        obtain ⟨d, hd, hdid, _⟩ := hc.dels r hr
        exact hfresh d hd (hdid.trans ((eid_beq_iff _ _).mp hb))
      obtain ⟨it, hf⟩ := findMergeItem_exists prepared.items y.id ⟨y, hyitems, rfl⟩
      have hitid : it.id = y.id := findMergeItem_some_id _ _ _ hf
      have hitmem := mem_of_findMergeItem _ _ _ hf
      have hity : it = y := nodup_map_inj MergeItem.id prepared.items hu it hitmem y hyitems hitid
      have hc1 : (it.prepareCount == 1) = true := by rw [hity]; exact hyvis
      have hrep := replaceMergeItem_some prepared.items it hitmem
        ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem) rfl
      have hf' : findMergeItem prepared.items y.id = some it := hf
      cases h : applyNewEvent prepared next with
      | some m => exact ⟨m, rfl⟩
      | none =>
          exfalso
          simp [applyNewEvent, hop, applyNewDeletion, hnorec, resolveDeletion, hres, hf',
            hrep] at h
          exact h (beq_iff_eq.mp hc1)

/-! ## Whole-graph success -/

/-- **Replay success on valid graphs (conditional on `RestrictionLaw`).** If a
    structurally valid graph has valid edit indices in the sense of the
    paper's graph-validity condition (for the totalized replay), the
    executable replay succeeds. -/
theorem walk_succeeds (X : EventGraph) (hB : RestrictsBelow X)
    (hvalid : StructurallyValid X) (hidx : ValidIndices egWalkerReplayTotal X) :
    ∃ s, replayEgWalkerState X = some s := by
  obtain ⟨sch, hsch⟩ := topologicalEvents_succeeds_of_structurallyValid X hvalid
  have htopo := topoOrder_of_schedule X sch hsch
  have key : ∀ n, n ≤ sch.length →
      ∃ ctx, (sch.take n).foldlM (replayOneEvent X) emptyReplayContext = some ctx := by
    intro n
    induction n with
    | zero => intro _; exact ⟨emptyReplayContext, rfl⟩
    | succ n ih =>
        intro hn
        obtain ⟨ctx, hctx⟩ := ih (by omega)
        have hlt : n < sch.length := by omega
        let d := sch[n]
        have hsplit : sch = sch.take n ++ d :: sch.drop (n + 1) := by
          simp [d]
        obtain ⟨hinv, _, happlied⟩ := walk_prefix_invariants X sch hvalid htopo (sch.take n) []
          (d :: sch.drop (n + 1)) emptyReplayContext ctx (by rw [List.nil_append]; exact hsplit)
          rfl (walkInvariant_empty X) effectInv_empty hctx
        simp only [List.nil_append] at happlied
        have hmat := materialised_prefix X sch hvalid htopo (sch.take n) []
          (d :: sch.drop (n + 1)) emptyReplayContext ctx (by rw [List.nil_append]; exact hsplit)
          rfl (walkInvariant_empty X) (by
            refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hctx
        have hu := unique_merge_ids_fold X _ emptyReplayContext ctx empty_unique_merge_ids hctx
        obtain ⟨prepared, hprep⟩ := prepare_succeeds X sch (sch.take n) (sch.drop (n + 1)) d
          ctx.merge ctx.prepareVersion hvalid htopo hsplit
          (happlied ▸ ⟨hinv.pctx, hinv.hist.1.2, hmat⟩) hinv.counts
          (happlied ▸ hinv.verApplied) (happlied ▸ hinv.verClosed) (happlied ▸ hinv.causal)
        have hprep' : prepareForEvent ctx.merge X ctx.applied ctx.prepareVersion d =
            some prepared := by rw [happlied]; exact hprep
        -- the prepare view is the replay of the causal past
        obtain ⟨sY, hsY, hdocY⟩ := prepare_reconstruction X hB sch (sch.take n)
          (sch.drop (n + 1)) d ctx prepared hvalid hsch hsplit hctx hprep'
        have hdX : d ∈ X := topologicalEvents_only_input_events X sch d hsch (List.getElem_mem hlt)
        have htotal : egWalkerReplayTotal (eventsBefore X d) =
            prepareTaggedDocument prepared.items := by
          unfold egWalkerReplayTotal replayEgWalkerTagged
          rw [eventsBefore_eq_causalPast X hvalid.2.1, hsY]
          exact hdocY
        have hidxd := hidx d hdX
        rw [htotal] at hidxd
        have hpcPrep : PrepCtx ctx.applied prepared :=
          (prepFacts_prepare ctx.applied X ctx.merge prepared ctx.prepareVersion d hprep'
            ⟨hinv.pctx, hinv.hist.1.2, hmat⟩).pctx
        have huPrep : UniqueMergeIds prepared.items := by
          have := prepare_proj ctx.merge prepared X ctx.applied ctx.prepareVersion d hu hprep'
          unfold UniqueMergeIds
          have hids := congrArg (List.map (fun t : EventId × Char × Bool => t.1)) this.1
          rw [List.map_map, List.map_map] at hids
          change prepared.items.map MergeItem.id = ctx.merge.items.map MergeItem.id at hids
          rw [hids]; exact hu
        have hfresh : ∀ prior ∈ ctx.applied, prior.id ≠ d.id := by
          intro prior hprior
          rw [happlied] at hprior
          exact topo_fresh_at_prefix X sch _ _ d htopo hsplit prior hprior
        obtain ⟨merged, hmerged⟩ := apply_succeeds ctx.applied prepared d hpcPrep huPrep hfresh
          hidxd
        refine ⟨{ merge := merged, applied := ctx.applied ++ [d], prepareVersion := d.id :: parentVersionIds X d }, ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.foldlM_append, hctx]
        simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
        rw [(replayOneEvent_iff_witness X ctx _ d).mpr ⟨prepared, merged, hprep', hmerged, rfl⟩]
        rfl
  obtain ⟨ctx, hctx⟩ := key sch.length (Nat.le_refl _)
  rw [List.take_length] at hctx
  refine ⟨ctx.merge, ?_⟩
  unfold replayEgWalkerState
  rw [hsch]
  simp [hctx]

end EgWalker
