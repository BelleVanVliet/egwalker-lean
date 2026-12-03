import EgWalker.Proofs.Reorder.SwapLemmas

/-!
# Schedule independence, part 3: adjacent concurrent edits commute

For two events adjacent in two topological orders (`… x y …` and `… y x …`),
the two orders replay successfully together and end in equivalent contexts,
whenever **at least one of them is a deletion**.

* `ins_del_commute`: an insertion and a deletion commute.
* `del_del_commute`: two deletions commute.

Two concurrent *insertions* are deliberately not covered. That case is the
CRDT convergence property of the insertion scan (the open part of B2).

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## The executable step as a function of the state -/

/-- The prepared state for `e`, in normal form. -/
def stepState (G : EventGraph) (ctx : ReplayContext) (e : Event) : MergeState :=
  { items := normalizeItems ctx.merge.items ctx.merge.deletions (parentVersionIds G e),
    deletions := ctx.merge.deletions }

theorem walk_prepare_exists (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    prepareForEvent ctx.merge G ctx.applied ctx.prepareVersion e = some (stepState G ctx e) := by
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G s hvalid ht pre [] (e :: post)
    emptyReplayContext ctx (by rw [hs]; simp) rfl (walkInvariant_empty G) effectInv_empty hr
  simp only [List.nil_append] at happ
  have hmat := materialised_prefix G s hvalid ht pre [] (e :: post) emptyReplayContext ctx
    (by rw [hs]; simp) rfl (walkInvariant_empty G)
    (by refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hr
  obtain ⟨p, hp⟩ := prepare_succeeds G s pre post e ctx.merge ctx.prepareVersion hvalid ht hs
    (happ ▸ ⟨hinv.pctx, hinv.hist.1.2, hmat⟩) hinv.counts
    (happ ▸ hinv.verApplied) (happ ▸ hinv.verClosed) (happ ▸ hinv.causal)
  have hp' : prepareForEvent ctx.merge G ctx.applied ctx.prepareVersion e = some p := by
    rw [happ]; exact hp
  obtain ⟨hn, hd⟩ := walk_prepared_normal G s pre post e ctx p hvalid ht hs hr hp'
  rw [hp']
  congr 1
  cases p; simp only at hn hd; simp [stepState, hn, hd]

theorem walk_step_forward (G s pre post : EventGraph) (e : Event) (ctx ctx' : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (h : replayOneEvent G ctx e = some ctx') :
    applyNewEvent (stepState G ctx e) e = some ctx'.merge := by
  obtain ⟨p, m, hp, hm, hout⟩ := (replayOneEvent_iff_witness G ctx ctx' e).mp h
  rw [walk_prepare_exists G s pre post e ctx hvalid ht hs hr] at hp
  cases hp
  rw [hout]; exact hm

theorem walk_step_backward (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (m : MergeState)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (h : applyNewEvent (stepState G ctx e) e = some m) :
    replayOneEvent G ctx e =
      some { merge := m, applied := ctx.applied ++ [e],
             prepareVersion := e.id :: parentVersionIds G e } :=
  (replayOneEvent_iff_witness G ctx _ e).mpr
    ⟨_, m, walk_prepare_exists G s pre post e ctx hvalid ht hs hr, h, rfl⟩

/-! ## Algebra on record cores -/

/-- The core-level effect of `setEff`. -/
def coreSetEff (t : EventId) (c : EventId × Char × Bool × Option EventId × Option EventId) :
    EventId × Char × Bool × Option EventId × Option EventId :=
  if c.1 = t then (c.1, c.2.1, false, c.2.2.2) else c

theorem core_setEff (t : EventId) (x : MergeItem) :
    itemCore (setEff t x) = coreSetEff t (itemCore x) := by
  unfold setEff coreSetEff itemCore
  by_cases h : x.id = t
  · subst h
    have hs : (x.id == x.id) = true := (eid_beq_iff _ _).mpr rfl
    simp [hs]
  · have : (x.id == t) = false := by rw [beq_eq_decide_eid]; simp [h]
    simp [this, h]

theorem map_core {f : MergeItem → MergeItem} {g} (l : MergeItems)
    (h : ∀ x ∈ l, itemCore (f x) = g (itemCore x)) :
    (l.map f).map itemCore = (l.map itemCore).map g := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx; exact h x hx

theorem core_normalize (l : MergeItems) (D : List RecordedDeletion) (V : List EventId) :
    (normalizeItems l D V).map itemCore = l.map itemCore := normalizeItems_core l D V

/-- The executable deletion's replacement, seen on cores, is `setEff`. -/
theorem core_del_replace (l : MergeItems) (hu : UniqueMergeIds l) (it : MergeItem)
    (hit : it ∈ l) :
    (l.map (fun x => if x.id == it.id then
        ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem)
        else x)).map itemCore = (l.map itemCore).map (coreSetEff it.id) := by
  apply map_core
  intro x hx
  cases hb : x.id == it.id
  · simp only [Bool.false_eq_true, ite_false]
    have : ¬ x.id = it.id := by intro h; rw [(eid_beq_iff _ _).mpr h] at hb; cases hb
    unfold coreSetEff itemCore; simp [this]
  · simp only [ite_true]
    have hx' : x = it := nodup_map_inj MergeItem.id l hu x hx it hit ((eid_beq_iff _ _).mp hb)
    subst hx'
    unfold coreSetEff itemCore; simp

theorem normalize_core_congr_setEff (l : MergeItems) (hu : UniqueMergeIds l) (it : MergeItem)
    (hit : it ∈ l) (D : List RecordedDeletion) (V : List EventId) :
    normalizeItems (l.map (fun x => if x.id == it.id then
        ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem)
        else x)) D V = normalizeItems (l.map (setEff it.id)) D V := by
  apply normalizeItems_congr
  rw [core_del_replace l hu it hit]
  rw [map_core l (fun x _ => core_setEff it.id x)]

/-! ## Facts at a pair of adjacent positions -/

theorem pv_excludes_later (G pre post : EventGraph) (a b : Event)
    (hvalid : StructurallyValid G) (ht : TopoOrder G (pre ++ a :: b :: post)) :
    (parentVersionIds G a).contains b.id = false := by
  have hall := topo_parentVersion_available G _ pre (b :: post) a hvalid ht rfl
  cases h : (parentVersionIds G a).contains b.id
  · rfl
  · exfalso
    obtain ⟨y, hy, hyid⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hall b.id ((contains_eq_true_iff _ _).mp h))
    have hnd := ht.nodup
    rw [List.map_append, List.map_cons, List.map_cons] at hnd
    exact (List.nodup_append.mp hnd).2.2 y.id (List.mem_map.mpr ⟨y, hy, rfl⟩) b.id
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((eid_beq_iff _ _).mp hyid)

theorem items_fresh_at (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    ∀ z ∈ ctx.merge.items, z.id ≠ e.id := by
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G s hvalid ht pre [] (e :: post)
    emptyReplayContext ctx (by rw [hs]; simp) rfl (walkInvariant_empty G) effectInv_empty hr
  simp only [List.nil_append] at happ
  intro z hz heq
  obtain ⟨f, hf, hfid, _⟩ := hinv.pctx.prov z hz
  rw [happ] at hf
  exact topo_fresh_at_prefix G s pre post e ht hs f hf (hfid.trans heq)

theorem fold_two (G : EventGraph) (ctx : ReplayContext) (x y : Event) (c₁ c : ReplayContext)
    (h₁ : replayOneEvent G ctx x = some c₁) (h₂ : replayOneEvent G c₁ y = some c) :
    [x, y].foldlM (replayOneEvent G) ctx = some c := by
  simp only [List.foldlM_cons, List.foldlM_nil, h₁]
  simp [h₂]

theorem fold_two_inv (G : EventGraph) (ctx : ReplayContext) (x y : Event) (c : ReplayContext)
    (h : [x, y].foldlM (replayOneEvent G) ctx = some c) :
    ∃ c₁, replayOneEvent G ctx x = some c₁ ∧ replayOneEvent G c₁ y = some c := by
  simp only [List.foldlM_cons, List.foldlM_nil] at h
  cases h₁ : replayOneEvent G ctx x with
  | none => rw [h₁] at h; simp at h
  | some c₁ =>
      simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      cases h₂ : replayOneEvent G c₁ y with
      | none => simp [h₂] at h
      | some c' => simp [h₂] at h; exact ⟨c₁, rfl, by rw [h₂, h]⟩

theorem fold_append_one (G : EventGraph) (pre : EventGraph) (e : Event) (ctx c : ReplayContext)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (h : replayOneEvent G ctx e = some c) :
    (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c := by
  rw [List.foldlM_append, hr]; simp [h]

/-! ## An insertion and a deletion commute -/

theorem ins_del_core (G pre post : EventGraph) (x y : Event) (i j : Nat) (v : Char)
    (ctx : ReplayContext) (hvalid : StructurallyValid G)
    (h₁ : TopoOrder G (pre ++ x :: y :: post)) (h₂ : TopoOrder G (pre ++ y :: x :: post))
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hx : x.op = .insert i v) (hy : y.op = .delete j) (mA mB : MergeState)
    (hA : applyNewEvent (stepState G ctx x) x = some mA)
    (hB : applyNewEvent (stepState G ctx y) y = some mB) :
    ∃ c₁ c₂, [x, y].foldlM (replayOneEvent G) ctx = some c₁ ∧
      [y, x].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  -- notation and basic facts
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hWyx : (parentVersionIds G y).contains x.id = false := pv_excludes_later G pre post y x hvalid h₂
  have hWxy : (parentVersionIds G x).contains y.id = false := pv_excludes_later G pre post x y hvalid h₁
  have hfx := items_fresh_at G _ pre (y :: post) x ctx hvalid h₁ rfl hr
  have hfy := items_fresh_at G _ pre (x :: post) y ctx hvalid h₂ rfl hr
  let D := ctx.merge.deletions
  let L := ctx.merge.items
  -- the insertion's shape
  have hA' : applyNewInsertion (stepState G ctx x) x.id i v = some mA := by
    simpa [applyNewEvent, hx] using hA
  obtain ⟨gap, nI, hgap, hnid, _, _, _, hmA, hmAd⟩ :=
    applyNewInsertion_full_shape _ mA x.id i v hA'
  let pos := scanInsertionGap (stepState G ctx x).items nI gap
  have hlenSx : (stepState G ctx x).items.length = L.length := by
    simp [stepState, normalizeItems, L]
  have hpos : pos ≤ L.length := by
    rw [← hlenSx]
    exact scanInsertionGap_le _ nI gap (prepareGapIndex_spec _ _ _ hgap).1
  -- the deletion's shape
  have hB' : applyNewDeletion (stepState G ctx y) y.id j = some mB := by
    simpa [applyNewEvent, hy] using hB
  obtain ⟨it, hit, _, hmB, hmBd⟩ := applyNewDeletion_shape _ mB y.id j hB'
  have hitL : ∃ w ∈ L, w.id = it.id := by
    have hit' : itemCore it ∈ (stepState G ctx y).items.map itemCore := List.mem_map.mpr ⟨it, hit, rfl⟩
    simp only [stepState] at hit'
    rw [core_normalize] at hit'
    obtain ⟨w, hw, hwc⟩ := List.mem_map.mp hit'
    exact ⟨w, hw, congrArg (fun c => c.1) hwc⟩
  obtain ⟨w, hwL, hwid⟩ := hitL
  have hxt : x.id ≠ it.id := fun h => hfx w hwL (hwid.trans h.symm)
  have huSy : UniqueMergeIds (stepState G ctx y).items := by
    unfold UniqueMergeIds stepState normalizeItems; rw [List.map_map]; exact hu
  -- order x, y
  let cx : ReplayContext := { merge := mA, applied := ctx.applied ++ [x], prepareVersion := x.id :: parentVersionIds G x }
  have hcx : replayOneEvent G ctx x = some cx :=
    walk_step_backward G _ pre (y :: post) x ctx mA hvalid h₁ rfl hr hA
  have hrx := fold_append_one G pre x ctx cx hr hcx
  let nI' : MergeItem := { nI with prepareCount := expectedCountOf D (parentVersionIds G y) nI.id }
  have hnI'vis : visibleInPrepare nI' = false := by
    simp only [visibleInPrepare, nI', expectedCountOf, hnid, hWyx]; rfl
  have hSxy : stepState G cx y =
      { stepState G ctx y with items := (stepState G ctx y).items.insertIdx pos nI' } := by
    simp only [stepState, cx]
    rw [hmAd, hmA]
    simp only [stepState]
    rw [normalize_insertIdx, normalize_normalize]
    rfl
  have hE3 := applyNewDeletion_insert_invisible (stepState G ctx y) pos nI' y.id j hnI'vis
    (by simp [stepState, normalizeItems]; exact hpos)
    (by
      intro z hz
      have hz' : itemCore z ∈ L.map itemCore := by
        have := (List.mem_map (f := itemCore)).mpr ⟨z, hz, rfl⟩
        simp only [stepState] at this
        rwa [core_normalize] at this
      obtain ⟨u, hu', huc⟩ := List.mem_map.mp hz'
      have : z.id = u.id := (congrArg (fun c => c.1) huc).symm
      rw [this]; show u.id ≠ nI.id; rw [hnid]; exact hfx u hu')
  have hBy : applyNewEvent (stepState G cx y) y =
      some { mB with items := mB.items.insertIdx pos nI' } := by
    simp only [applyNewEvent, hy]
    rw [hSxy, hE3, hB']; rfl
  have hcxy := walk_step_backward G _ (pre ++ [x]) post y cx _ hvalid (by simpa using h₁) rfl hrx hBy
  -- order y, x
  let cy : ReplayContext := { merge := mB, applied := ctx.applied ++ [y], prepareVersion := y.id :: parentVersionIds G y }
  have hcy : replayOneEvent G ctx y = some cy :=
    walk_step_backward G _ pre (x :: post) y ctx mB hvalid h₂ rfl hr hB
  have hry := fold_append_one G pre y ctx cy hr hcy
  have hSyx : stepState G cy x =
      { { stepState G ctx x with deletions := { deletionId := y.id, targetId := it.id } :: D } with
        items := (stepState G ctx x).items.map (setEff it.id) } := by
    simp only [stepState, cy]
    rw [hmBd, hmB]
    congr 1
    rw [normalize_cons_irrelevant _ _ _ _ hWxy]
    simp only [stepState]
    rw [normalize_core_congr_setEff
      (normalizeItems ctx.merge.items ctx.merge.deletions (parentVersionIds G y)) huSy it hit,
      normalize_setEff, normalize_normalize]
  have hAx : applyNewEvent (stepState G cy x) x =
      some { items := mA.items.map (setEff it.id), deletions := { deletionId := y.id, targetId := it.id } :: D } := by
    simp only [applyNewEvent, hx]
    rw [hSyx]
    have k1 := applyNewInsertion_setEff ({ stepState G ctx x with
      deletions := { deletionId := y.id, targetId := it.id } :: D }) it.id x.id i v hxt
    have k2 := applyNewInsertion_dels (stepState G ctx x)
      ({ deletionId := y.id, targetId := it.id } :: D) x.id i v
    rw [k2, hA'] at k1
    exact k1
  have hcyx := walk_step_backward G _ (pre ++ [y]) post x cy _ hvalid (by simpa using h₂) rfl hry hAx
  refine ⟨_, _, fold_two G ctx x y cx _ hcx hcxy, fold_two G ctx y x cy _ hcy hcyx, ?_⟩
  -- equivalence of the two results
  refine ⟨?_, ?_, ?_⟩
  · show (mB.items.insertIdx pos nI').map itemCore = (mA.items.map (setEff it.id)).map itemCore
    have lhs : (mB.items.insertIdx pos nI').map itemCore =
        ((ctx.merge.items.map itemCore).map (coreSetEff it.id)).insertIdx pos (itemCore nI) := by
      rw [map_insertIdx, hmB, core_del_replace _ huSy it hit]
      simp only [stepState]; rw [core_normalize]; rfl
    have rhs : (mA.items.map (setEff it.id)).map itemCore =
        ((ctx.merge.items.map itemCore).map (coreSetEff it.id)).insertIdx pos (itemCore nI) := by
      rw [map_core _ (fun z _ => core_setEff it.id z), hmA, map_insertIdx, map_insertIdx]
      simp only [stepState]; rw [core_normalize]
      have hc : coreSetEff it.id (itemCore nI) = itemCore nI := by
        unfold coreSetEff
        have : ¬ (itemCore nI).1 = it.id := by simp only [itemCore, hnid]; exact hxt
        simp [this]
      rw [hc]
      rfl
    exact lhs.trans rhs.symm
  · intro r
    show r ∈ mB.deletions ↔ r ∈ ({ deletionId := y.id, targetId := it.id } :: D)
    rw [hmBd]; rfl
  · intro z
    show z ∈ (ctx.applied ++ [x]) ++ [y] ↔ z ∈ (ctx.applied ++ [y]) ++ [x]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- An insertion followed by a deletion can be swapped. -/
theorem ins_del_forward (G pre post : EventGraph) (x y : Event) (i j : Nat) (v : Char)
    (ctx c₁ : ReplayContext) (hvalid : StructurallyValid G)
    (h₁ : TopoOrder G (pre ++ x :: y :: post)) (h₂ : TopoOrder G (pre ++ y :: x :: post))
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hx : x.op = .insert i v) (hy : y.op = .delete j)
    (h : [x, y].foldlM (replayOneEvent G) ctx = some c₁) :
    ∃ c₂, [y, x].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  obtain ⟨cx, hcx, hcxy⟩ := fold_two_inv G ctx x y c₁ h
  have hA := walk_step_forward G _ pre (y :: post) x ctx cx hvalid h₁ rfl hr hcx
  have hrx := fold_append_one G pre x ctx cx hr hcx
  have hBy := walk_step_forward G _ (pre ++ [x]) post y cx c₁ hvalid (by simpa using h₁) rfl hrx hcxy
  -- recover the deletion at ctx
  have hcx' := walk_step_backward G _ pre (y :: post) x ctx cx.merge hvalid h₁ rfl hr hA
  rw [hcx] at hcx'
  have hcxeq := Option.some.inj hcx'
  have hA' : applyNewInsertion (stepState G ctx x) x.id i v = some cx.merge := by
    simpa [applyNewEvent, hx] using hA
  obtain ⟨gap, nI, hgap, hnid, _, _, _, hmA, hmAd⟩ := applyNewInsertion_full_shape _ _ x.id i v hA'
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hWyx := pv_excludes_later G pre post y x hvalid h₂
  have hfx := items_fresh_at G _ pre (y :: post) x ctx hvalid h₁ rfl hr
  let pos := scanInsertionGap (stepState G ctx x).items nI gap
  let nI' : MergeItem := { nI with prepareCount := expectedCountOf ctx.merge.deletions (parentVersionIds G y) nI.id }
  have hnI'vis : visibleInPrepare nI' = false := by
    simp only [visibleInPrepare, nI', expectedCountOf, hnid, hWyx]; rfl
  have hSxy : stepState G cx y =
      { stepState G ctx y with items := (stepState G ctx y).items.insertIdx pos nI' } := by
    simp only [stepState]
    rw [hmAd, hmA]
    simp only [stepState]
    rw [normalize_insertIdx, normalize_normalize]
    rfl
  have hpos : pos ≤ (stepState G ctx y).items.length := by
    have h1 := scanInsertionGap_le _ nI gap (prepareGapIndex_spec _ _ _ hgap).1
    simp [stepState, normalizeItems] at h1 ⊢; exact h1
  have hE3 := applyNewDeletion_insert_invisible (stepState G ctx y) pos nI' y.id j hnI'vis hpos
    (by
      intro z hz
      have hz' : itemCore z ∈ ctx.merge.items.map itemCore := by
        have := (List.mem_map (f := itemCore)).mpr ⟨z, hz, rfl⟩
        simp only [stepState] at this
        rwa [core_normalize] at this
      obtain ⟨u, hu', huc⟩ := List.mem_map.mp hz'
      have : z.id = u.id := (congrArg (fun c => c.1) huc).symm
      rw [this]; show u.id ≠ nI.id; rw [hnid]; exact hfx u hu')
  have hBy' : applyNewDeletion { stepState G ctx y with
      items := (stepState G ctx y).items.insertIdx pos nI' } y.id j = some c₁.merge := by
    rw [← hSxy]; simpa [applyNewEvent, hy] using hBy
  rw [hE3] at hBy'
  obtain ⟨mB, hmB, _⟩ := Option.map_eq_some_iff.mp hBy'
  have hB : applyNewEvent (stepState G ctx y) y = some mB := by
    simp only [applyNewEvent, hy]; exact hmB
  obtain ⟨c₁', c₂, h₁', h₂', heq⟩ := ins_del_core G pre post x y i j v ctx hvalid h₁ h₂ hr hx hy
    cx.merge mB hA hB
  rw [h] at h₁'
  cases h₁'
  exact ⟨c₂, h₂', heq⟩

theorem ctxEquiv_symm {c₁ c₂ : ReplayContext} (h : CtxEquiv c₁ c₂) : CtxEquiv c₂ c₁ :=
  ⟨h.items.symm, fun r => (h.dels r).symm, fun x => (h.applied x).symm⟩

/-! ## The state after a deletion, seen from a concurrent event -/

theorem stepState_after_del (G : EventGraph) (ctx : ReplayContext) (d z : Event) (j : Nat)
    (m : MergeState) (hu : UniqueMergeIds ctx.merge.items)
    (hd : applyNewDeletion (stepState G ctx d) d.id j = some m)
    (hW : (parentVersionIds G z).contains d.id = false) :
    ∃ t, m.deletions = { deletionId := d.id, targetId := t } :: ctx.merge.deletions ∧
      (∃ w ∈ ctx.merge.items, w.id = t) ∧
      m.items.map itemCore = (ctx.merge.items.map itemCore).map (coreSetEff t) ∧
      ∀ c' : ReplayContext, c'.merge = m →
        stepState G c' z =
          { { stepState G ctx z with deletions :=
                { deletionId := d.id, targetId := t } :: ctx.merge.deletions } with
            items := (stepState G ctx z).items.map (setEff t) } := by
  obtain ⟨it, hit, _, hmB, hmBd⟩ := applyNewDeletion_shape _ m d.id j hd
  have huS : UniqueMergeIds (normalizeItems ctx.merge.items ctx.merge.deletions
      (parentVersionIds G d)) := by
    unfold UniqueMergeIds normalizeItems; rw [List.map_map]; exact hu
  refine ⟨it.id, hmBd, ?_, ?_, ?_⟩
  · have hit' : itemCore it ∈ (stepState G ctx d).items.map itemCore :=
      List.mem_map.mpr ⟨it, hit, rfl⟩
    simp only [stepState] at hit'
    rw [core_normalize] at hit'
    obtain ⟨w, hw, hwc⟩ := List.mem_map.mp hit'
    exact ⟨w, hw, congrArg (fun c => c.1) hwc⟩
  · rw [hmB, core_del_replace (stepState G ctx d).items huS it hit]
    simp only [stepState]; rw [core_normalize]
  · intro c' hc'
    simp only [stepState]
    rw [hc', hmBd, hmB]
    congr 1
    rw [normalize_cons_irrelevant _ _ _ _ hW]
    simp only [stepState]
    rw [normalize_core_congr_setEff _ huS it hit, normalize_setEff, normalize_normalize]

theorem coreSetEff_comm (a b : EventId) (c : EventId × Char × Bool × Option EventId × Option EventId) :
    coreSetEff a (coreSetEff b c) = coreSetEff b (coreSetEff a c) := by
  rcases c with ⟨c1, c2, c3, c4, c5⟩
  unfold coreSetEff
  by_cases ha : c1 = a
  · subst ha
    by_cases hb : c1 = b
    · subst hb; simp
    · simp [hb]
  · by_cases hb : c1 = b
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- A deletion followed by an insertion can be swapped. -/
theorem del_ins_forward (G pre post : EventGraph) (y x : Event) (i j : Nat) (v : Char)
    (ctx c₂ : ReplayContext) (hvalid : StructurallyValid G)
    (h₁ : TopoOrder G (pre ++ x :: y :: post)) (h₂ : TopoOrder G (pre ++ y :: x :: post))
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hx : x.op = .insert i v) (hy : y.op = .delete j)
    (h : [y, x].foldlM (replayOneEvent G) ctx = some c₂) :
    ∃ c₁, [x, y].foldlM (replayOneEvent G) ctx = some c₁ ∧ CtxEquiv c₂ c₁ := by
  obtain ⟨cy, hcy, hcyx⟩ := fold_two_inv G ctx y x c₂ h
  have hB := walk_step_forward G _ pre (x :: post) y ctx cy hvalid h₂ rfl hr hcy
  have hry := fold_append_one G pre y ctx cy hr hcy
  have hAx := walk_step_forward G _ (pre ++ [y]) post x cy c₂ hvalid (by simpa using h₂) rfl hry
    hcyx
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hWxy := pv_excludes_later G pre post x y hvalid h₁
  have hfx := items_fresh_at G _ pre (y :: post) x ctx hvalid h₁ rfl hr
  have hB' : applyNewDeletion (stepState G ctx y) y.id j = some cy.merge := by
    simpa [applyNewEvent, hy] using hB
  obtain ⟨t, _, ⟨w, hwL, hwt⟩, _, hS⟩ := stepState_after_del G ctx y x j cy.merge hu hB' hWxy
  have hxt : x.id ≠ t := fun h => hfx w hwL (hwt.trans h.symm)
  rw [hS cy rfl] at hAx
  have k1 := applyNewInsertion_setEff ({ stepState G ctx x with
    deletions := { deletionId := y.id, targetId := t } :: ctx.merge.deletions }) t x.id i v hxt
  have k2 := applyNewInsertion_dels (stepState G ctx x)
    ({ deletionId := y.id, targetId := t } :: ctx.merge.deletions) x.id i v
  rw [k2] at k1
  have hAx' : applyNewInsertion { { stepState G ctx x with deletions :=
      { deletionId := y.id, targetId := t } :: ctx.merge.deletions } with
      items := (stepState G ctx x).items.map (setEff t) } x.id i v = some c₂.merge := by
    simpa [applyNewEvent, hx] using hAx
  rw [k1] at hAx'
  obtain ⟨m', hm', _⟩ := Option.map_eq_some_iff.mp hAx'
  obtain ⟨mA, hmA, _⟩ := Option.map_eq_some_iff.mp hm'
  have hA : applyNewEvent (stepState G ctx x) x = some mA := by
    simp only [applyNewEvent, hx]; exact hmA
  obtain ⟨c₁, c₂', h₁', h₂', heq⟩ := ins_del_core G pre post x y i j v ctx hvalid h₁ h₂ hr hx hy
    mA cy.merge hA hB
  rw [h] at h₂'
  cases h₂'
  exact ⟨c₁, h₁', ctxEquiv_symm heq⟩

/-! ## Two deletions commute -/

theorem del_del_forward (G pre post : EventGraph) (x y : Event) (i j : Nat)
    (ctx c₁ : ReplayContext) (hvalid : StructurallyValid G)
    (h₁ : TopoOrder G (pre ++ x :: y :: post)) (h₂ : TopoOrder G (pre ++ y :: x :: post))
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hx : x.op = .delete i) (hy : y.op = .delete j)
    (h : [x, y].foldlM (replayOneEvent G) ctx = some c₁) :
    ∃ c₂, [y, x].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hWyx := pv_excludes_later G pre post y x hvalid h₂
  have hWxy := pv_excludes_later G pre post x y hvalid h₁
  have hxy : x.id ≠ y.id := by
    intro heq
    have hnd := h₁.nodup
    rw [List.map_append, List.map_cons, List.map_cons] at hnd
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (heq ▸ List.mem_cons_self ..)
  -- order x, y
  obtain ⟨cx, hcx, hcxy⟩ := fold_two_inv G ctx x y c₁ h
  have hA := walk_step_forward G _ pre (y :: post) x ctx cx hvalid h₁ rfl hr hcx
  have hrx := fold_append_one G pre x ctx cx hr hcx
  have hBy := walk_step_forward G _ (pre ++ [x]) post y cx c₁ hvalid (by simpa using h₁) rfl hrx
    hcxy
  have hA' : applyNewDeletion (stepState G ctx x) x.id i = some cx.merge := by
    simpa [applyNewEvent, hx] using hA
  obtain ⟨ta, hdA, _, hcA, hSa⟩ := stepState_after_del G ctx x y i cx.merge hu hA' hWyx
  rw [hSa cx rfl] at hBy
  have hdupY : (recordedDeletionTarget { stepState G ctx y with deletions :=
      { deletionId := x.id, targetId := ta } :: ctx.merge.deletions } y.id).isSome =
      (recordedDeletionTarget (stepState G ctx y) y.id).isSome := by
    unfold recordedDeletionTarget
    simp only [stepState]
    rw [List.find?_cons]
    have : (x.id == y.id) = false := by rw [beq_eq_decide_eid]; simp [hxy]
    simp [this]
  have k4 := applyNewDeletion_setEff ({ stepState G ctx y with deletions :=
      { deletionId := x.id, targetId := ta } :: ctx.merge.deletions }) ta y.id j
  have k5 := applyNewDeletion_dels (stepState G ctx y)
    ({ deletionId := x.id, targetId := ta } :: ctx.merge.deletions) y.id j hdupY
  rw [k5] at k4
  have hBy' : applyNewDeletion { { stepState G ctx y with deletions :=
      { deletionId := x.id, targetId := ta } :: ctx.merge.deletions } with
      items := (stepState G ctx y).items.map (setEff ta) } y.id j = some c₁.merge := by
    simpa [applyNewEvent, hy] using hBy
  rw [k4] at hBy'
  obtain ⟨m', hm', hc₁⟩ := Option.map_eq_some_iff.mp hBy'
  obtain ⟨mB, hmB, hm'eq⟩ := Option.map_eq_some_iff.mp hm'
  obtain ⟨tb, hdB, _, hcB, hSb⟩ := stepState_after_del G ctx y x j mB hu hmB hWxy
  -- order y, x
  let cy : ReplayContext := { merge := mB, applied := ctx.applied ++ [y], prepareVersion := y.id :: parentVersionIds G y }
  have hB : applyNewEvent (stepState G ctx y) y = some mB := by
    simp only [applyNewEvent, hy]; exact hmB
  have hcy : replayOneEvent G ctx y = some cy :=
    walk_step_backward G _ pre (x :: post) y ctx mB hvalid h₂ rfl hr hB
  have hry := fold_append_one G pre y ctx cy hr hcy
  have hdupX : (recordedDeletionTarget { stepState G ctx x with deletions :=
      { deletionId := y.id, targetId := tb } :: ctx.merge.deletions } x.id).isSome =
      (recordedDeletionTarget (stepState G ctx x) x.id).isSome := by
    unfold recordedDeletionTarget
    simp only [stepState]
    rw [List.find?_cons]
    have : (y.id == x.id) = false := by rw [beq_eq_decide_eid]; simp [Ne.symm hxy]
    simp [this]
  have k4' := applyNewDeletion_setEff ({ stepState G ctx x with deletions :=
      { deletionId := y.id, targetId := tb } :: ctx.merge.deletions }) tb x.id i
  have k5' := applyNewDeletion_dels (stepState G ctx x)
    ({ deletionId := y.id, targetId := tb } :: ctx.merge.deletions) x.id i hdupX
  rw [k5', hA'] at k4'
  have hAx : applyNewEvent (stepState G cy x) x =
      some { items := cx.merge.items.map (setEff tb),
             deletions := cx.merge.deletions.take 1 ++
               { deletionId := y.id, targetId := tb } :: ctx.merge.deletions } := by
    simp only [applyNewEvent, hx]
    rw [hSb cy rfl]
    exact k4'
  have hcyx := walk_step_backward G _ (pre ++ [y]) post x cy _ hvalid (by simpa using h₂) rfl
    hry hAx
  refine ⟨_, fold_two G ctx y x cy _ hcy hcyx, ?_⟩
  have happ1 : c₁.applied = ctx.applied ++ [x] ++ [y] := by
    rw [replayOneEvent_applied_exact G cx c₁ y hcxy, replayOneEvent_applied_exact G ctx cx x hcx]
  refine ⟨?_, ?_, ?_⟩
  · show c₁.merge.items.map itemCore = (cx.merge.items.map (setEff tb)).map itemCore
    rw [← hc₁, ← hm'eq]
    show (mB.items.map (setEff ta)).map itemCore = (cx.merge.items.map (setEff tb)).map itemCore
    rw [map_core _ (fun z _ => core_setEff ta z), map_core _ (fun z _ => core_setEff tb z),
      hcA, hcB]
    simp only [List.map_map]
    apply List.map_congr_left
    intro c _
    exact coreSetEff_comm ta tb (itemCore c)
  · intro r
    show r ∈ c₁.merge.deletions ↔ r ∈ cx.merge.deletions.take 1 ++
      { deletionId := y.id, targetId := tb } :: ctx.merge.deletions
    rw [← hc₁, ← hm'eq]
    show r ∈ mB.deletions.take 1 ++ { deletionId := x.id, targetId := ta } :: ctx.merge.deletions ↔ _
    rw [hdA, hdB]
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · intro z
    show z ∈ c₁.applied ↔ z ∈ (ctx.applied ++ [y]) ++ [x]
    rw [happ1]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- **Adjacent swap.** Two adjacent events, not both insertions, can be
    exchanged without changing the replay's equivalence class. -/
theorem swap_adjacent (G pre post : EventGraph) (a b : Event) (ctx c₁ : ReplayContext)
    (hvalid : StructurallyValid G)
    (h₁ : TopoOrder G (pre ++ a :: b :: post)) (h₂ : TopoOrder G (pre ++ b :: a :: post))
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hnotII : ¬ ((∃ i v, a.op = .insert i v) ∧ (∃ i v, b.op = .insert i v)))
    (h : [a, b].foldlM (replayOneEvent G) ctx = some c₁) :
    ∃ c₂, [b, a].foldlM (replayOneEvent G) ctx = some c₂ ∧ CtxEquiv c₁ c₂ := by
  cases ha : a.op with
  | insert i v =>
      cases hb : b.op with
      | insert k w => exact absurd ⟨⟨i, v, ha⟩, ⟨k, w, hb⟩⟩ hnotII
      | delete j => exact ins_del_forward G pre post a b i j v ctx c₁ hvalid h₁ h₂ hr ha hb h
  | delete i =>
      cases hb : b.op with
      | insert k w => exact del_ins_forward G pre post a b k i w ctx c₁ hvalid h₂ h₁ hr hb ha h
      | delete j => exact del_del_forward G pre post a b i j ctx c₁ hvalid h₁ h₂ hr ha hb h

end EgWalker
