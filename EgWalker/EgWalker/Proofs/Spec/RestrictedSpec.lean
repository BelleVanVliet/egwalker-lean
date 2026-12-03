import EgWalker.Proofs.Reorder.OrderIndependence
import EgWalker.Proofs.Spec.ConditionalSpec

/-!
# Restricted unconditional correctness: histories without concurrent insertions

**This is a restricted theorem.** It covers valid event graphs in which no
two insertions are causally concurrent (concurrent deletions, and deletions
concurrent with insertions, are allowed). It does **not** replace or weaken
the full specification goal `egWalker_satisfies_strong_list_spec`, nor the
conditional `egWalker_strong_list_spec_of_restriction`.

Proof. For such graphs, the restriction law holds (`restriction_nci`):
replay `X` along the topological order "`Y`'s schedule, then the rest". By
order independence this is equivalent to `X`'s executable replay. Its first
segment is `Y`'s executable replay, and the remaining events (none in `Y`)
never change the `Y`-restricted view.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Closed sub-histories: ancestry and versions -/

theorem closed_ancestors (X Y : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) :
    ∀ a c, HappensBefore X a c → c ∈ Y.map Event.id → a ∈ Y.map Event.id := by
  intro a c h
  induction h with
  | direct hdp =>
      obtain ⟨ev, hev, hevid, hpar⟩ := hdp
      intro hc
      obtain ⟨y, hy, hyid⟩ := List.mem_map.mp hc
      have : y = ev := graph_event_eq_of_id X hX.1 y ev (hY.1 y hy) hev (hyid.trans hevid.symm)
      subst this
      obtain ⟨z, hz, hzid⟩ := hY.2.2 y hy _ hpar
      exact List.mem_map.mpr ⟨z, hz, hzid⟩
  | trans _ _ ih₁ ih₂ => intro hc; exact ih₁ (ih₂ hc)

theorem closed_contains (X Y : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) (ev : Event) (hev : ev ∈ X) (hid : ev.id ∈ Y.map Event.id) :
    ev ∈ Y := by
  obtain ⟨y, hy, hyid⟩ := List.mem_map.mp hid
  have : y = ev := graph_event_eq_of_id X hX.1 y ev (hY.1 y hy) hev hyid
  rw [← this]; exact hy

theorem closedSub_pv_verEq (X Y : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) (e : Event) (he : e ∈ Y) :
    VerEq (parentVersionIds Y e) (parentVersionIds X e) := by
  have hpar : ∀ p ∈ e.parents, p ∈ Y.map Event.id := by
    intro p hp
    obtain ⟨z, hz, hzid⟩ := hY.2.2 e he p hp
    exact List.mem_map.mpr ⟨z, hz, hzid⟩
  have hcontains : ∀ ev ∈ X, InVersion X e.parents ev.id → ev ∈ Y := by
    intro ev hev hin
    apply closed_contains X Y hX hY ev hev
    rcases hin with hp | ⟨tip, htip, hb⟩
    · exact hpar _ hp
    · exact closed_ancestors X Y hX hY _ _ hb (hpar tip htip)
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [contains_eq_true_iff, contains_eq_true_iff]
  unfold parentVersionIds
  rw [← inVersion_iff_mem_closure Y hY.2.2, ← inVersion_iff_mem_closure X hX.2.1]
  constructor
  · rintro (h | ⟨tip, htip, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨tip, htip, happensBefore_mono Y X hY.1 y tip hb⟩
  · rintro (h | ⟨tip, htip, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨tip, htip,
        happensBefore_transfer X Y e.parents hcontains y tip hb (Or.inl htip)⟩

theorem nci_closedSub (X Y : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) (h : NoConcurrentInsertions X) : NoConcurrentInsertions Y := by
  intro a ha b hb hne hia hib
  have toY : ∀ u w : Event, u ∈ Y → w ∈ Y → HappensBefore X u.id w.id →
      HappensBefore Y u.id w.id := by
    intro u w _ hw huw
    have hcontains : ∀ ev ∈ X, InVersion X [w.id] ev.id → ev ∈ Y := by
      intro ev hev hin
      apply closed_contains X Y hX hY ev hev
      rcases hin with hp | ⟨tip, htip, hb'⟩
      · simp at hp; rw [hp]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
      · simp at htip; subst htip
        exact closed_ancestors X Y hX hY _ _ hb' (List.mem_map.mpr ⟨w, hw, rfl⟩)
    exact happensBefore_transfer X Y [w.id] hcontains u.id w.id huw (Or.inl (by simp))
  rcases h a (hY.1 a ha) b (hY.1 b hb) hne hia hib with h' | h'
  · exact Or.inl (toY a b ha hb h')
  · exact Or.inr (toY b a hb ha h')

/-! ## A topological order of `X` that starts with `Y` -/

/-- The order "`Y`'s schedule, then the events of `X` outside `Y`". -/
def yFirst (sch schY Y : EventGraph) : EventGraph :=
  schY ++ sch.filter (fun e => !((Y.map Event.id).contains e.id))

theorem yFirst_topo (X Y sch schY : EventGraph) (hX : StructurallyValid X)
    (hY : ClosedSubHistory X Y) (hsch : TopoOrder X sch) (hschY : TopoOrder Y schY)
    (hidsY : ∀ i, i ∈ schY.map Event.id ↔ i ∈ Y.map Event.id) :
    TopoOrder X (yFirst sch schY Y) := by
  let P : Event → Bool := fun e => !((Y.map Event.id).contains e.id)
  have hP : ∀ e, P e = true ↔ e.id ∉ Y.map Event.id := by
    intro e
    show (!((Y.map Event.id).contains e.id)) = true ↔ _
    rw [Bool.not_eq_true', contains_eq_false_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hY.1 e (hschY.sub e h)
    · exact hsch.sub e (List.mem_filter.mp h).1
  · unfold yFirst
    rw [List.map_append, List.nodup_append]
    refine ⟨hschY.nodup, hsch.nodup.sublist ((List.filter_sublist).map _), ?_⟩
    intro i hi j hj hij
    subst hij
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    exact (hP e).mp (List.mem_filter.mp he).2 ((hidsY _).mp hi)
  · intro a e b hsplit q hq
    have hndT : ((yFirst sch schY Y).map Event.id).Nodup := by
      unfold yFirst
      rw [List.map_append, List.nodup_append]
      refine ⟨hschY.nodup, hsch.nodup.sublist ((List.filter_sublist).map _), ?_⟩
      intro i hi j hj hij
      subst hij
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hj
      exact (hP e').mp (List.mem_filter.mp he').2 ((hidsY _).mp hi)
    have he : e ∈ yFirst sch schY Y := by rw [hsplit]; simp
    rcases List.mem_append.mp he with heY | heR
    · obtain ⟨a₁, b₁, hs₁⟩ := List.append_of_mem heY
      have hsplit' : yFirst sch schY Y = a₁ ++ e :: (b₁ ++ sch.filter P) := by
        show schY ++ sch.filter P = _
        rw [hs₁]; simp only [List.append_assoc, List.cons_append]
      have ha := nodup_split_unique _ _ _ _ _ e hndT hsplit hsplit'
      subst ha
      obtain ⟨x, hx, hxq⟩ := hschY.parents a e b₁ hs₁ q hq
      exact ⟨x, hx, hxq⟩
    · have heS := (List.mem_filter.mp heR).1
      obtain ⟨a₀, b₀, hs₀⟩ := List.append_of_mem heS
      have hPe : P e = true := (List.mem_filter.mp heR).2
      have hfilt : sch.filter P = a₀.filter P ++ e :: b₀.filter P := by
        rw [hs₀, List.filter_append, List.filter_cons, ite_eq_left hPe]
      have hsplit' : yFirst sch schY Y = (schY ++ a₀.filter P) ++ e :: b₀.filter P := by
        show schY ++ sch.filter P = _
        rw [hfilt]; simp only [List.append_assoc]
      have ha := nodup_split_unique _ _ _ _ _ e hndT hsplit hsplit'
      subst ha
      obtain ⟨y₀, hy₀, hy₀q⟩ := hsch.parents a₀ e b₀ hs₀ q hq
      by_cases hyY : y₀.id ∈ Y.map Event.id
      · obtain ⟨y, hy, hyid⟩ := List.mem_map.mp ((hidsY _).mpr hyY)
        exact ⟨y, List.mem_append_left _ hy, hyid.trans hy₀q⟩
      · exact ⟨y₀, List.mem_append_right _ (List.mem_filter.mpr ⟨hy₀, (hP y₀).mpr hyY⟩), hy₀q⟩

/-! ## Events outside `Y` do not change the `Y`-restricted view -/

theorem itemPV_core (x : MergeItem) : itemPV x = ((itemCore x).1, (itemCore x).2.1) := rfl

theorem restricted_pv_of_core (l₁ l₂ : MergeItems) (P : EventId → Bool)
    (h : l₁.map itemCore = l₂.map itemCore) :
    (l₁.filter (fun x => P x.id)).map itemPV = (l₂.filter (fun x => P x.id)).map itemPV := by
  have key : ∀ l : MergeItems, (l.filter (fun x => P x.id)).map itemPV =
      ((l.map itemCore).filter (fun c => P c.1)).map (fun c => (c.1, c.2.1)) := by
    intro l
    rw [List.filter_map, List.map_map]
    rfl
  rw [key, key, h]

theorem step_outside_view (G : EventGraph) (ctx ctx' : ReplayContext) (e : Event)
    (P : EventId → Bool) (hu : UniqueMergeIds ctx.merge.items) (hP : P e.id = false)
    (hstep : replayOneEvent G ctx e = some ctx') :
    (ctx'.merge.items.filter (fun x => P x.id)).map itemPV =
        (ctx.merge.items.filter (fun x => P x.id)).map itemPV ∧
      ∀ r, (r ∈ ctx'.merge.deletions ∧ P r.deletionId = true) ↔
        (r ∈ ctx.merge.deletions ∧ P r.deletionId = true) := by
  obtain ⟨prepared, hprep, happ, hrecs⟩ :=
    replayOneEvent_preparation_preserves_deletion_records G ctx ctx' e hstep
  have hcore := prepare_core ctx.merge prepared G ctx.applied ctx.prepareVersion e hu hprep
  have hview₁ := restricted_pv_of_core prepared.items ctx.merge.items P hcore
  cases hop : e.op with
  | insert index value =>
      have h' : applyNewInsertion prepared e.id index value = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨_, nI, _, hnid, _, _, _, hitems, hdel⟩ :=
        applyNewInsertion_full_shape prepared ctx'.merge e.id index value h'
      refine ⟨?_, ?_⟩
      · rw [hitems, filter_insertIdx_false _ nI (by simp [hnid, hP]), hview₁]
      · intro r; rw [hdel, hrecs]
  | delete index =>
      have h' : applyNewDeletion prepared e.id index = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨it, hit, _, hitems, hdels⟩ := applyNewDeletion_shape prepared ctx'.merge e.id index h'
      have hup : UniqueMergeIds prepared.items := by
        unfold UniqueMergeIds
        have := congrArg (List.map (fun c => c.1)) hcore
        rw [List.map_map, List.map_map] at this
        change prepared.items.map MergeItem.id = ctx.merge.items.map MergeItem.id at this
        rw [this]; exact hu
      refine ⟨?_, ?_⟩
      · have hf : ((fun x : MergeItem => P x.id) ∘ fun x => if x.id == it.id then
            ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem)
            else x) = (fun x : MergeItem => P x.id) := by
          funext x; simp only [Function.comp]
          cases hb : x.id == it.id
          · simp
          · simp only [ite_true]; rw [(eid_beq_iff _ _).mp hb]
        rw [← hview₁, hitems, List.filter_map, List.map_map, hf]
        apply List.map_congr_left
        intro x hx
        simp only [Function.comp, itemPV]
        cases hb : x.id == it.id
        · simp
        · simp only [ite_true]
          have hxi := nodup_map_inj MergeItem.id prepared.items hup x (List.mem_filter.mp hx).1
            it hit ((eid_beq_iff _ _).mp hb)
          subst hxi; rfl
      · intro r
        rw [hdels, hrecs, List.mem_cons]
        constructor
        · rintro ⟨h | h, hr⟩
          · subst h; simp [hP] at hr
          · exact ⟨h, hr⟩
        · rintro ⟨h, hr⟩; exact ⟨Or.inr h, hr⟩

theorem fold_outside_view (G : EventGraph) (P : EventId → Bool) :
    ∀ (L : EventGraph) (ctx ctx' : ReplayContext),
      UniqueMergeIds ctx.merge.items → (∀ e ∈ L, P e.id = false) →
      L.foldlM (replayOneEvent G) ctx = some ctx' →
      (ctx'.merge.items.filter (fun x => P x.id)).map itemPV =
          (ctx.merge.items.filter (fun x => P x.id)).map itemPV ∧
        ∀ r, (r ∈ ctx'.merge.deletions ∧ P r.deletionId = true) ↔
          (r ∈ ctx.merge.deletions ∧ P r.deletionId = true) := by
  intro L
  induction L with
  | nil =>
      intro ctx ctx' _ _ h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ => Iff.rfl⟩
  | cons e rest ih =>
      intro ctx ctx' hu hP h
      simp only [List.foldlM_cons] at h
      cases hs : replayOneEvent G ctx e with
      | none => simp [hs] at h
      | some c₁ =>
          rw [hs] at h
          obtain ⟨a₁, b₁⟩ := step_outside_view G ctx c₁ e P hu (hP e (List.mem_cons_self ..)) hs
          obtain ⟨a₂, b₂⟩ := ih c₁ ctx' (replayOneEvent_preserves_unique_ids G ctx c₁ e hu hs)
            (fun e' he' => hP e' (List.mem_cons_of_mem _ he')) h
          exact ⟨a₂.trans a₁, fun r => (b₂ r).trans (b₁ r)⟩

/-! ## The restriction law without concurrent insertions -/

theorem restriction_of_swap (X Y : EventGraph) (sX : MergeState) (hX : StructurallyValid X)
    (hswap : AdjacentSwapLaw X) (hY : ClosedSubHistory X Y)
    (hrun : replayEgWalkerState X = some sX) :
    ∃ sY, replayEgWalkerState Y = some sY ∧ RestrictsTo sY sX Y := by
  have hYvalid := closedSub_structurallyValid X Y hX hY
  -- X's executable replay
  have hrun0 := hrun
  unfold replayEgWalkerState at hrun0
  cases hsch : topologicalEvents X with
  | none => simp [hsch] at hrun0
  | some sch =>
  cases hf : sch.foldlM (replayOneEvent X) emptyReplayContext with
  | none => simp [hsch, hf] at hrun0
  | some ctxX =>
  simp [hsch, hf] at hrun0
  subst hrun0
  -- Y's schedule
  obtain ⟨schY, hschY⟩ := topologicalEvents_succeeds_of_structurallyValid Y hYvalid
  have htX := topoOrder_of_schedule X sch hsch
  have htY := topoOrder_of_schedule Y schY hschY
  have hidsY : ∀ i, i ∈ schY.map Event.id ↔ i ∈ Y.map Event.id :=
    topologicalEvents_exact_ids Y schY hschY
  have htT := yFirst_topo X Y sch schY hX hY htX htY hidsY
  let P : Event → Bool := fun e => !((Y.map Event.id).contains e.id)
  -- same members
  have hmem : ∀ e, e ∈ sch ↔ e ∈ yFirst sch schY Y := by
    intro e
    constructor
    · intro he
      by_cases hy : e.id ∈ Y.map Event.id
      · have heY := closed_contains X Y hX hY e (htX.sub e he) hy
        exact List.mem_append_left _ (event_in_schedule Y schY hYvalid hschY e heY)
      · refine List.mem_append_right _ (List.mem_filter.mpr ⟨he, ?_⟩)
        show (!((Y.map Event.id).contains e.id)) = true
        rw [Bool.not_eq_true', contains_eq_false_iff]; exact hy
    · intro he
      exact event_in_schedule X sch hX hsch e (htT.sub e he)
  obtain ⟨cT, hcT, heqT⟩ := order_independence X hX hswap _ sch (yFirst sch schY Y) [] _ ctxX rfl
    (by simpa using htX) (by simpa using htT) hmem rfl hf
  -- split the Y-first fold
  unfold yFirst at hcT
  rw [List.foldlM_append] at hcT
  cases hY' : schY.foldlM (replayOneEvent X) emptyReplayContext with
  | none => rw [hY'] at hcT; simp at hcT
  | some cY' =>
  rw [hY'] at hcT
  change (sch.filter P).foldlM (replayOneEvent X) cY' = some cT at hcT
  -- Y's own replay agrees with the first segment
  obtain ⟨cY, hcY, hrel⟩ := replayFold_congr X Y schY emptyReplayContext emptyReplayContext cY'
    (fun e he y => (closedSub_pv_verEq X Y hX hY e (htY.sub e he) y).symm)
    ⟨rfl, rfl, fun _ => rfl⟩ hY'
  have hsY : replayEgWalkerState Y = some cY.merge := by
    unfold replayEgWalkerState; rw [hschY]; simp [hcY]
  refine ⟨cY.merge, hsY, ?_⟩
  rw [← hrel.1]
  -- facts about the first segment
  have htTpre : TopoOrder X (schY ++ []) := by
    refine ⟨fun e he => hY.1 e (htY.sub e (by simpa using he)), by simpa using htY.nodup, ?_⟩
    intro a e b hs q hq
    refine htT.parents a e (b ++ sch.filter P) ?_ q hq
    show schY ++ sch.filter P = _
    rw [show schY = a ++ e :: b by simpa using hs]
    simp only [List.append_assoc, List.cons_append]
  obtain ⟨hinvY, _, happY⟩ := walk_prefix_invariants X (schY ++ []) hX htTpre schY [] []
    emptyReplayContext cY' (by simp) rfl (walkInvariant_empty X) effectInv_empty hY'
  simp only [List.nil_append] at happY
  have huY := unique_merge_ids_fold X schY emptyReplayContext cY' empty_unique_merge_ids hY'
  let Q : EventId → Bool := fun i => (Y.map Event.id).contains i
  have hItemsY : ∀ x ∈ cY'.merge.items, Q x.id = true := by
    intro x hx
    obtain ⟨f, hf', hfid, _⟩ := hinvY.pctx.prov x hx
    rw [happY] at hf'
    simp only [Q, contains_eq_true_iff, ← hfid]
    exact (hidsY _).mp (List.mem_map.mpr ⟨f, hf', rfl⟩)
  have hDelsY : ∀ r ∈ cY'.merge.deletions, Q r.deletionId = true := by
    intro r hr
    obtain ⟨d, hd, hdid, _⟩ := hinvY.pctx.dels r hr
    rw [happY] at hd
    simp only [Q, contains_eq_true_iff, ← hdid]
    exact (hidsY _).mp (List.mem_map.mpr ⟨d, hd, rfl⟩)
  obtain ⟨hview, hdview⟩ := fold_outside_view X Q (sch.filter P) cY' cT huY
    (fun e he => by
      have h := (List.mem_filter.mp he).2
      show (Y.map Event.id).contains e.id = false
      revert h
      show (!((Y.map Event.id).contains e.id)) = true → _
      cases (Y.map Event.id).contains e.id <;> simp) hcT
  refine ⟨?_, ?_⟩
  · have hfY : cY'.merge.items.filter (fun x => Q x.id) = cY'.merge.items :=
      List.filter_eq_self.mpr hItemsY
    rw [← hfY, ← hview]
    exact (restricted_pv_of_core _ _ Q heqT.items).symm
  · intro r
    constructor
    · intro hr
      have hq := hDelsY r hr
      obtain ⟨h1, h2⟩ := (hdview r).mpr ⟨hr, hq⟩
      exact ⟨(heqT.dels r).mpr h1, h2⟩
    · rintro ⟨hr, hq⟩
      exact ((hdview r).mp ⟨(heqT.dels r).mp hr, hq⟩).1

theorem restriction_nci (X Y : EventGraph) (sX : MergeState) (hX : StructurallyValid X)
    (hnci : NoConcurrentInsertions X) (hY : ClosedSubHistory X Y)
    (hrun : replayEgWalkerState X = some sX) :
    ∃ sY, replayEgWalkerState Y = some sY ∧ RestrictsTo sY sX Y :=
  restriction_of_swap X Y sX hX (adjacentSwap_of_nci X hX hnci) hY hrun

theorem restrictsBelow_of_nci (X : EventGraph) (hX : StructurallyValid X)
    (hnci : NoConcurrentInsertions X) : RestrictsBelow X := by
  intro Z Y sZ hZ hY hs
  exact restriction_nci Z Y sZ (closedSub_structurallyValid X Z hX hZ)
    (nci_closedSub X Z hX hZ hnci) hY hs

/-! ## The restricted theorem -/

/-- **Restricted unconditional correctness.** For every valid event graph in
    which no two insertions are concurrent, the executable Eg-walker replay
    satisfies the body of the strong list specification. Concurrent deletions
    are allowed. This is a *restricted* result. (Historical: the full specification
    for arbitrary graphs was open here; it is now proved as
    `egWalker_satisfies_strong_list_spec`.) -/
theorem egWalker_strong_list_spec_no_concurrent_insertions (G : EventGraph)
    (hnci : NoConcurrentInsertions G) (hG : ValidEventGraph egWalkerReplayTotal G) :
    ∃ order : EventId → EventId → Prop,
      ValidListOrder G order ∧
      ∀ e ∈ G,
        let history := localHistory G e
        let doc := egWalkerReplayTotal history
        CorrectElements egWalkerReplayTotal history doc ∧
        RespectsListOrder order doc ∧
        CorrectInsertionPosition e doc :=
  strongListSpecAt_of_restrictsBelow G hG.1 hG.2 (restrictsBelow_of_nci G hG.1 hnci)

/-! ## B2 reduced to the insertion-swap law -/

/-- The restriction law follows from the local insertion-swap law. -/
theorem restrictionLaw_of_insertionSwapLaw (hI : InsertionSwapLaw) : RestrictionLaw :=
  fun X Y sX hX hY hrun =>
    restriction_of_swap X Y sX hX (adjacentSwap_of_insertionSwap hI X hX) hY hrun

/-- **The strong list specification for the executable, assuming only that two
    adjacent concurrent insertions can be exchanged** (`InsertionSwapLaw`, an
    explicit hypothesis, not an axiom). -/
theorem egWalker_strong_list_spec_of_insertion_swap (hI : InsertionSwapLaw) :
    StrongListSpec egWalkerReplayTotal :=
  egWalker_strong_list_spec_of_restriction (restrictionLaw_of_insertionSwapLaw hI)

end EgWalker
