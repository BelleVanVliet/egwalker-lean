import EgWalker.Proofs.Causal.SchedulePrefix
import EgWalker.Proofs.Spec.InsertionPosition

/-!
# The restriction law (B) and prepare-state reconstruction (A′)

`RestrictionLaw` is the single remaining CRDT obligation: replaying a causally
closed sub-history `Y` of `X` yields exactly `X`'s records restricted to `Y`,
in the same order, and exactly the deletion records issued by `Y`'s events.
It is stated here as a `Prop` and is **not** assumed globally or as an axiom;
theorems that need it take it as an explicit hypothesis.

Under that hypothesis we prove **prepare-state reconstruction (A′)**. At
every step of the real walk, the prepare-visible document equals the
effect document obtained by replaying that event's causal past. This is the
link between Eg-walker's retreat/advance machinery and the specification's
`replay (eventsBefore graph e)`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- `Y` is a causally closed sub-history of `X` (as a set of events, in any
    list order). -/
def ClosedSubHistory (X Y : EventGraph) : Prop :=
  (∀ y ∈ Y, y ∈ X) ∧ (Y.map Event.id).Nodup ∧
    ∀ y ∈ Y, ∀ p ∈ y.parents, ∃ z ∈ Y, z.id = p

/-- Identity/value projection of a record. -/
def itemPV (x : MergeItem) : EventId × Char := (x.id, x.value)

/-- `sY` is `sX` restricted to the events of `Y`. -/
def RestrictsTo (sY sX : MergeState) (Y : EventGraph) : Prop :=
  sY.items.map itemPV =
      (sX.items.filter (fun x => (Y.map Event.id).contains x.id)).map itemPV ∧
    ∀ r, r ∈ sY.deletions ↔
      (r ∈ sX.deletions ∧ (Y.map Event.id).contains r.deletionId = true)

/-- **(B) The restriction law** — the remaining CRDT convergence obligation. -/
def RestrictionLaw : Prop :=
  ∀ (X Y : EventGraph) (sX : MergeState),
    StructurallyValid X → ClosedSubHistory X Y →
    replayEgWalkerState X = some sX →
    ∃ sY, replayEgWalkerState Y = some sY ∧ RestrictsTo sY sX Y

/-! ## Closed sub-histories are structurally valid -/

theorem closedSub_structurallyValid (X Y : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) : StructurallyValid Y := by
  refine ⟨hY.2.1, hY.2.2, ?_⟩
  intro y hy hcyc
  exact hX.2.2 y (hY.1 y hy) (happensBefore_mono Y X hY.1 y.id y.id hcyc)

theorem prefixGraph_closedSub (X sch pre post : EventGraph)
    (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ post) :
    ClosedSubHistory X (prefixGraph X pre) :=
  ⟨fun y hy => ((mem_prefixGraph X pre y).mp hy).1,
   hvalid.1.sublist ((List.filter_sublist).map Event.id),
   prefixGraph_validParents X sch pre post hsch hsplit hvalid⟩

theorem causalPast_closedSub (G : EventGraph) (hvalid : StructurallyValid G)
    (F : List EventId) : ClosedSubHistory G (causalPast G F) := by
  refine ⟨fun y hy => ((mem_causalPast G F y).mp hy).1,
    hvalid.1.sublist ((List.filter_sublist).map Event.id), ?_⟩
  intro y hy p hp
  obtain ⟨hyG, hyc⟩ := (mem_causalPast G F y).mp hy
  obtain ⟨pe, hpe, hpeid⟩ := hvalid.2.1 y hyG p hp
  refine ⟨pe, (mem_causalPast G F pe).mpr ⟨hpe, ?_⟩, hpeid⟩
  rw [hpeid]
  exact causalClosureIds_parent_closed G hvalid.2.1 F y hyG hyc p hp

theorem closedSub_trans (X Y Z : EventGraph) (hY : ClosedSubHistory X Y)
    (hZ : ClosedSubHistory Y Z) : ClosedSubHistory X Z :=
  ⟨fun z hz => hY.1 z (hZ.1 z hz), hZ.2.1, hZ.2.2⟩

/-- Restriction holds for every closed sub-history of `X` (a local form of
    `RestrictionLaw`, which is all the specification proofs use). -/
def RestrictsBelow (X : EventGraph) : Prop :=
  ∀ (Z Y : EventGraph) (sZ : MergeState), ClosedSubHistory X Z → ClosedSubHistory Z Y →
    replayEgWalkerState Z = some sZ →
    ∃ sY, replayEgWalkerState Y = some sY ∧ RestrictsTo sY sZ Y

theorem closedSub_refl (X : EventGraph) (hX : StructurallyValid X) : ClosedSubHistory X X :=
  ⟨fun _ h => h, hX.1, hX.2.1⟩

theorem restrictsBelow_of_law (hB : RestrictionLaw) (X : EventGraph)
    (hX : StructurallyValid X) : RestrictsBelow X :=
  fun Z Y sZ hZ hY hs => hB Z Y sZ (closedSub_structurallyValid X Z hX hZ) hY hs

theorem restrictsBelow_mono (X Z : EventGraph) (h : RestrictsBelow X)
    (hZ : ClosedSubHistory X Z) : RestrictsBelow Z :=
  fun Z' Y s hZ' hY hs => h Z' Y s (closedSub_trans X Z Z' hZ hZ') hY hs

/-! ## Prepare steps change only prepare counts -/

/-- With unique record IDs, a one-record replacement keeps every record's
    identity, value and effect flag in place. -/
theorem map_replace_proj (items : MergeItems) (hu : UniqueMergeIds items)
    (it : MergeItem) (hit : it ∈ items) (c : Nat) :
    (items.map (fun x => if x.id == it.id then { it with prepareCount := c } else x)).map
        (fun x => (x.id, x.value, x.effectVisible)) =
      items.map (fun x => (x.id, x.value, x.effectVisible)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]
  cases hb : x.id == it.id
  · simp
  · simp only [ite_true]
    have hxid : x.id = it.id := (eid_beq_iff _ _).mp hb
    have : x = it := by
      unfold UniqueMergeIds at hu
      exact nodup_map_inj MergeItem.id items hu x hx it hit hxid
    subst this; rfl

theorem map_replace_unique (items : MergeItems) (hu : UniqueMergeIds items)
    (it : MergeItem) (c : Nat) :
    UniqueMergeIds (items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x)) := by
  unfold UniqueMergeIds at *
  have : (items.map (fun x => if x.id == it.id then { it with prepareCount := c } else x)).map
      MergeItem.id = items.map MergeItem.id := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    cases hb : x.id == it.id
    · simp
    · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb).symm
  rw [this]; exact hu

/-- Prepare steps on unique records preserve the (id, value, effect) list. -/
theorem prepFold_proj (f : MergeState → Event → Option MergeState)
    (hf : ∀ s s' e, f s e = some s' → ∃ it ∈ s.items, ∃ c, s'.items = s.items.map
      (fun x => if x.id == it.id then { it with prepareCount := c } else x) ∧
      s'.deletions = s.deletions) :
    ∀ (L : EventGraph) (s s' : MergeState), L.foldlM f s = some s' →
      UniqueMergeIds s.items →
      s'.items.map (fun x => (x.id, x.value, x.effectVisible)) =
        s.items.map (fun x => (x.id, x.value, x.effectVisible)) ∧
      UniqueMergeIds s'.items ∧ s'.deletions = s.deletions := by
  intro L
  induction L with
  | nil =>
      intro s s' h hu
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨rfl, hu, rfl⟩
  | cons e rest ih =>
      intro s s' h hu
      simp only [List.foldlM_cons] at h
      cases hstep : f s e with
      | none => simp [hstep] at h
      | some s₁ =>
          rw [hstep] at h
          obtain ⟨it, hit, c, hitems, hdel⟩ := hf s s₁ e hstep
          have hu₁ : UniqueMergeIds s₁.items := by
            rw [hitems]; exact map_replace_unique s.items hu it c
          have hp₁ : s₁.items.map (fun x => (x.id, x.value, x.effectVisible)) =
              s.items.map (fun x => (x.id, x.value, x.effectVisible)) := by
            rw [hitems]; exact map_replace_proj s.items hu it hit c
          obtain ⟨h1, h2, h3⟩ := ih s₁ s' h hu₁
          exact ⟨h1.trans hp₁, h2, h3.trans hdel⟩

theorem prepare_proj (s s' : MergeState) (graph applied : EventGraph)
    (V : List EventId) (next : Event) (hu : UniqueMergeIds s.items)
    (hrun : prepareForEvent s graph applied V next = some s') :
    s'.items.map (fun x => (x.id, x.value, x.effectVisible)) =
      s.items.map (fun x => (x.id, x.value, x.effectVisible)) ∧
    s'.deletions = s.deletions := by
  unfold prepareForEvent at hrun
  dsimp only at hrun
  split at hrun
  · unfold changePrepareVersion at hrun
    cases hret : (eventsToRetreat applied V (parentVersionIds graph next)).foldlM
        (fun current event => retreatAppliedEvent current event) s with
    | none => simp [hret] at hrun
    | some s₁ =>
        simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
        obtain ⟨p₁, u₁, d₁⟩ := prepFold_proj retreatAppliedEvent retreatAppliedEvent_map_form
          _ s s₁ hret hu
        obtain ⟨p₂, _, d₂⟩ := prepFold_proj advanceAppliedEvent advanceAppliedEvent_map_form
          _ s₁ s' hrun u₁
        exact ⟨p₂.trans p₁, d₂.trans d₁⟩
  · cases hrun

/-! ## Unique record IDs along every walk prefix -/

theorem unique_merge_ids_fold (graph : EventGraph) :
    ∀ (L : EventGraph) (ctx ctx' : ReplayContext),
      UniqueMergeIds ctx.merge.items →
      L.foldlM (replayOneEvent graph) ctx = some ctx' →
      UniqueMergeIds ctx'.merge.items := by
  intro L
  induction L with
  | nil =>
      intro ctx ctx' hu h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact hu
  | cons e rest ih =>
      intro ctx ctx' hu h
      simp only [List.foldlM_cons] at h
      cases hs : replayOneEvent graph ctx e with
      | none => simp [hs] at h
      | some c₁ =>
          rw [hs] at h
          exact ih c₁ ctx' (replayOneEvent_preserves_unique_ids graph ctx c₁ e hu hs) h

/-! ## A′: prepare-state reconstruction -/

theorem filter_map_comm_pv (l : MergeItems) (p : EventId → Bool) :
    (l.filter (fun x => p x.id)).map itemPV =
      (l.map itemPV).filter (fun q => p q.1) := by
  rw [List.filter_map]; rfl

/-- **(A′) Prepare-state reconstruction.** Assume the restriction law. At the
    position of event `d` in the schedule of a structurally valid graph `X`,
    the prepare-visible document of the prepared state equals the effect
    document of the executable replay of `d`'s causal past. -/
theorem prepare_reconstruction (X : EventGraph) (hB : RestrictsBelow X)
    (sch pre post : EventGraph) (d : Event) (ctx : ReplayContext)
    (prepared : MergeState)
    (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ d :: post)
    (hrun : pre.foldlM (replayOneEvent X) emptyReplayContext = some ctx)
    (hprep : prepareForEvent ctx.merge X ctx.applied ctx.prepareVersion d =
      some prepared) :
    ∃ sY, replayEgWalkerState (causalPast X d.parents) = some sY ∧
      effectTaggedDocument sY.items = prepareTaggedDocument prepared.items := by
  -- invariants at the prefix
  have htopo := topoOrder_of_schedule X sch hsch
  obtain ⟨hinv, heff, happlied⟩ := walk_prefix_invariants X sch hvalid htopo pre [] (d :: post)
    emptyReplayContext ctx (by rw [hsplit]; simp) rfl (walkInvariant_empty X)
    effectInv_empty hrun
  simp only [List.nil_append] at happlied
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold X pre emptyReplayContext ctx empty_unique_merge_ids hrun
  -- B1: the prefix graph replays to the prefix state
  have hsplit₁ : sch = pre ++ (d :: post) := hsplit
  have hP := replay_prefixGraph X sch pre (d :: post) ctx hvalid hsch hsplit₁ hrun
  have hPsub := prefixGraph_closedSub X sch pre (d :: post) hvalid hsch hsplit₁
  have hPvalid := closedSub_structurallyValid X _ hvalid hPsub
  -- the causal past of d is closed inside the prefix graph
  let Y := causalPast X d.parents
  have hWpre : ∀ y ∈ parentVersionIds X d, y ∈ pre.map Event.id := by
    have hall := topologicalEvents_parentVersion_available X sch pre post d hvalid hsch hsplit
    intro y hy
    obtain ⟨earlier, hearlier, hbeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    exact List.mem_map.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mp hbeq⟩
  have hYsub : ClosedSubHistory (prefixGraph X pre) Y := by
    have hc := causalPast_closedSub X hvalid d.parents
    refine ⟨?_, hc.2.1, hc.2.2⟩
    intro y hy
    obtain ⟨hyX, hyc⟩ := (mem_causalPast X d.parents y).mp hy
    exact (mem_prefixGraph X pre y).mpr ⟨hyX, hWpre y.id hyc⟩
  obtain ⟨sY, hsY, hres⟩ := hB _ Y ctx.merge hPsub hYsub hP
  refine ⟨sY, hsY, ?_⟩
  -- facts about sY
  obtain ⟨schY, resY, hschY, hfoldY, _, _, hdocY⟩ :=
    replayEgWalkerTagged_has_execution Y (effectTaggedDocument sY.items)
      (by unfold replayEgWalkerTagged; rw [hsY]; rfl)
  have hYvalid := closedSub_structurallyValid X Y hvalid (causalPast_closedSub X hvalid _)
  have hresY : resY.merge = sY := by
    have : replayEgWalkerState Y = some resY.merge := by
      unfold replayEgWalkerState; rw [hschY]; simp [hfoldY]
    rw [hsY] at this; exact (Option.some.inj this).symm
  have heffY : EffectInv sY := by
    have := (walk_prefix_invariants Y schY hYvalid (topoOrder_of_schedule Y schY hschY) schY [] [] emptyReplayContext resY
      (by simp) rfl (walkInvariant_empty Y) effectInv_empty hfoldY).2.1
    rw [← hresY]; exact this
  -- facts about the prepared state
  let W := parentVersionIds X d
  have hchange : changePrepareVersion ctx.merge pre ctx.prepareVersion W = some prepared := by
    rw [← topo_prepare_eq_change X sch pre post d ctx.merge
      ctx.prepareVersion hvalid htopo hsplit, ← happlied]
    exact hprep
  obtain ⟨hmatch, _⟩ := closed_prepare_count_law X sch pre post d ctx.merge prepared
    ctx.prepareVersion hvalid htopo hsplit (happlied ▸ hinv.pctx) hinv.counts
    (happlied ▸ hinv.verApplied) (happlied ▸ hinv.verClosed) (happlied ▸ hinv.causal) hchange
  obtain ⟨hproj, hdels⟩ := prepare_proj ctx.merge prepared X ctx.applied ctx.prepareVersion d
    hu hprep
  -- Y-membership is W-membership
  have hYW : ∀ i, (Y.map Event.id).contains i = W.contains i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [contains_eq_true_iff, contains_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ((mem_causalPast X d.parents y).mp hy).2
    · intro hi
      -- every ID in W names an event of X (all of them were scheduled before d)
      obtain ⟨y, hy, hyid⟩ := List.mem_map.mp (hWpre i hi)
      have hyX : y ∈ X := topologicalEvents_only_input_events X sch y hsch
        (by rw [hsplit]; exact List.mem_append_left _ hy)
      exact ⟨y, (mem_causalPast X d.parents y).mpr ⟨hyX, by rw [hyid]; exact hi⟩, hyid⟩
  -- predicate describing visibility, as a function of the ID only
  let vis : EventId → Bool := fun i => W.contains i &&
    !(ctx.merge.deletions.any (fun r => W.contains r.deletionId && (r.targetId == i)))
  -- prepare-visible ⇔ vis
  have hprepVis : ∀ x ∈ prepared.items, visibleInPrepare x = vis x.id := by
    intro x hx
    unfold visibleInPrepare
    rw [hmatch x hx]
    unfold expectedPrepareCount
    rw [hdels]
    cases hW : W.contains x.id
    · simp [vis, hW]
    · simp only [ite_true, vis, hW, Bool.true_and]
      cases hany : ctx.merge.deletions.any (fun r => W.contains r.deletionId && (r.targetId == x.id))
      · have : (ctx.merge.deletions.filter (fun r =>
            W.contains r.deletionId && (r.targetId == x.id))).length = 0 := by
          apply filter_length_zero_of
          intro r hr
          cases h : (W.contains r.deletionId && (r.targetId == x.id))
          · rfl
          · have : ctx.merge.deletions.any (fun r =>
                W.contains r.deletionId && (r.targetId == x.id)) = true :=
              List.any_eq_true.mpr ⟨r, hr, h⟩
            rw [hany] at this; cases this
        rw [this]; rfl
      · obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp hany
        have : (ctx.merge.deletions.filter (fun r =>
            W.contains r.deletionId && (r.targetId == x.id))).length ≠ 0 := by
          intro h0
          rw [List.length_eq_zero_iff] at h0
          have : r ∈ ctx.merge.deletions.filter (fun r =>
              W.contains r.deletionId && (r.targetId == x.id)) := List.mem_filter.mpr ⟨hr, hrt⟩
          rw [h0] at this; cases this
        generalize (ctx.merge.deletions.filter (fun r =>
            W.contains r.deletionId && (r.targetId == x.id))).length = L at this ⊢
        simp only [Bool.not_true]
        cases hc : (1 + L == 1)
        · rfl
        · simp at hc; omega
  -- effect-visible in sY ⇔ vis, for records of sY
  have hYitems := hres.1
  have hYVis : ∀ x ∈ sY.items, visibleInEffect x = vis x.id := by
    intro x hx
    have hxY : (Y.map Event.id).contains x.id = true := by
      have hm : itemPV x ∈ sY.items.map itemPV := List.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hYitems] at hm
      obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hm
      have hzid : z.id = x.id := congrArg Prod.fst hzx
      rw [← hzid]; exact (List.mem_filter.mp hz).2
    apply Bool.eq_iff_iff.mpr
    unfold visibleInEffect
    rw [heffY x hx]
    simp only [vis, Bool.and_eq_true, Bool.not_eq_true', ← hYW, hxY, true_and]
    constructor
    · intro hall
      cases hany : ctx.merge.deletions.any (fun r =>
          (Y.map Event.id).contains r.deletionId && (r.targetId == x.id))
      · rfl
      · obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp hany
        rw [Bool.and_eq_true] at hrt
        exact absurd ((eid_beq_iff _ _).mp hrt.2)
          (hall r ((hres.2 r).mpr ⟨hr, hrt.1⟩))
    · intro hnone r hr heq
      obtain ⟨hrX, hrY⟩ := (hres.2 r).mp hr
      have : ctx.merge.deletions.any (fun r =>
          (Y.map Event.id).contains r.deletionId && (r.targetId == x.id)) = true :=
        List.any_eq_true.mpr ⟨r, hrX, by rw [hrY, (eid_beq_iff _ _).mpr heq]; rfl⟩
      rw [hnone] at this; cases this
  -- assemble
  have hvisW : ∀ x ∈ ctx.merge.items, vis x.id = true → W.contains x.id = true := by
    intro x _ h; simp only [vis, Bool.and_eq_true] at h; exact h.1
  unfold effectTaggedDocument prepareTaggedDocument
  rw [List.filter_congr (fun x hx => hYVis x hx), List.filter_congr (fun x hx => hprepVis x hx)]
  -- both sides are the (id, value) list of ctx.merge restricted by `vis`
  have hl : (sY.items.filter (fun x => vis x.id)).map (fun item => (item.id, item.value)) =
      (sY.items.map itemPV).filter (fun q => vis q.1) := filter_map_comm_pv _ _
  have hr : (prepared.items.filter (fun x => vis x.id)).map (fun item => (item.id, item.value)) =
      (prepared.items.map itemPV).filter (fun q => vis q.1) := filter_map_comm_pv _ _
  rw [hl, hr, hYitems]
  have hpv : prepared.items.map itemPV = ctx.merge.items.map itemPV := by
    have h := congrArg (List.map (fun t : EventId × Char × Bool => (t.1, t.2.1))) hproj
    rw [List.map_map, List.map_map] at h
    exact h
  rw [hpv, filter_map_comm_pv, List.filter_filter]
  apply List.filter_congr
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  simp only [itemPV, hYW]
  cases h : vis x.id
  · simp
  · simp [hvisW x hx h]

/-! ## Local histories are closed sub-histories -/

theorem localHistory_closedSub (G : EventGraph) (hvalid : StructurallyValid G) (a : Event)
    (ha : a ∈ G) : ClosedSubHistory G (localHistory G a) := by
  have hHvalid := localHistory_structurallyValid G hvalid a ha
  rw [localHistory_eq G hvalid.2.1]
  refine ⟨?_, hHvalid.1, hHvalid.2.1⟩
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]; exact ha
  · exact ((mem_causalPast G _ y).mp h).1

end EgWalker
