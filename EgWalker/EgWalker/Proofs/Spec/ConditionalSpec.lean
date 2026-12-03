import EgWalker.Proofs.WalkInvariant.ReplaySuccess

/-!
# The strong list specification for the real executable, assuming B2

Main result of this module:

```
theorem egWalker_strong_list_spec_of_restriction (hB : RestrictionLaw) :
    StrongListSpec egWalkerReplayTotal
```

`egWalkerReplayTotal g = (replayEgWalkerTagged g).getD []` is the actual
executable. The default is never used on graphs the specification quantifies
over (`walk_succeeds`). `RestrictionLaw` is an explicit hypothesis (B2), not an
axiom. (Historical note: `RestrictionLaw` was later proved,
`restrictionLaw_holds` in `Correctness.lean`, and the original
`egWalker_satisfies_strong_list_spec` is now proved.)

The witness list order is position in the final record list of the full
replay. Eg-walker never reorders records, and `RestrictionLaw` says every
local replay sees a restriction of that list.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## A generic preservation principle for prepare steps -/

theorem prepare_preserves (P : MergeState → Prop)
    (hP : ∀ s s' (it : MergeItem) c, it ∈ s.items →
      s'.items = s.items.map (fun x =>
        if x.id == it.id then { it with prepareCount := c } else x) →
      s'.deletions = s.deletions → P s → P s')
    (s s' : MergeState) (graph applied : EventGraph) (V : List EventId) (next : Event)
    (hrun : prepareForEvent s graph applied V next = some s') (hs : P s) : P s' := by
  have hfold : ∀ (f : MergeState → Event → Option MergeState),
      (∀ s s' e, f s e = some s' → ∃ it ∈ s.items, ∃ c, s'.items = s.items.map
        (fun x => if x.id == it.id then { it with prepareCount := c } else x) ∧
        s'.deletions = s.deletions) →
      ∀ (L : EventGraph) (s s' : MergeState), L.foldlM f s = some s' → P s → P s' := by
    intro f hf L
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
            obtain ⟨it, hit, c, hitems, hdel⟩ := hf s s₁ e hstep
            exact ih s₁ s' h (hP s s₁ it c hit hitems hdel hs)
  unfold prepareForEvent at hrun
  dsimp only at hrun
  split at hrun
  · unfold changePrepareVersion at hrun
    cases hret : (eventsToRetreat applied V (parentVersionIds graph next)).foldlM
        (fun current event => retreatAppliedEvent current event) s with
    | none => simp [hret] at hrun
    | some s₁ =>
        simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
        exact hfold advanceAppliedEvent advanceAppliedEvent_map_form _ s₁ s' hrun
          (hfold retreatAppliedEvent retreatAppliedEvent_map_form _ s s₁ hret hs)
  · cases hrun

/-! ## Value provenance -/

/-- Each record's character is the character inserted by its event. -/
def ValueProv (applied : EventGraph) (s : MergeState) : Prop :=
  ∀ x ∈ s.items, ∃ e ∈ applied, e.id = x.id ∧ ∃ i, e.op = .insert i x.value

theorem valueProv_step (graph : EventGraph) (ctx ctx' : ReplayContext) (next : Event)
    (h : ValueProv ctx.applied ctx.merge)
    (hstep : replayOneEvent graph ctx next = some ctx') :
    ValueProv ctx'.applied ctx'.merge := by
  obtain ⟨prepared, hprep, happ, _⟩ :=
    replayOneEvent_preparation_preserves_deletion_records graph ctx ctx' next hstep
  rw [replayOneEvent_applied_exact graph ctx ctx' next hstep]
  have hP : ValueProv ctx.applied prepared := by
    apply prepare_preserves (ValueProv ctx.applied) _ ctx.merge prepared graph ctx.applied
      ctx.prepareVersion next hprep h
    intro s s' it c hit hitems _ hs y hy
    rw [hitems] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    subst hxy
    cases hb : x.id == it.id
    · simp only [Bool.false_eq_true, ite_false]; exact hs x hx
    · simp only [ite_true]; exact hs it hit
  cases hop : next.op with
  | insert index value =>
      have hrun' : applyNewInsertion prepared next.id index value = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨_, newItem, _, hid, hval, _, _, hitems, _⟩ :=
        applyNewInsertion_full_shape prepared ctx'.merge next.id index value hrun'
      intro y hy
      rw [hitems] at hy
      rcases mem_insertIdx_cases _ _ _ _ hy with h' | h'
      · subst h'
        exact ⟨next, by simp, hid.symm, index, by rw [hop, hval]⟩
      · obtain ⟨e, he, heid, rest⟩ := hP y h'
        exact ⟨e, List.mem_append_left _ he, heid, rest⟩
  | delete index =>
      have hrun' : applyNewDeletion prepared next.id index = some ctx'.merge := by
        simpa [applyNewEvent, hop] using happ
      obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape prepared ctx'.merge next.id index hrun'
      intro y hy
      rw [hitems] at hy
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      subst hxy
      cases hb : x.id == it.id
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨e, he, heid, rest⟩ := hP x hx
        exact ⟨e, List.mem_append_left _ he, heid, rest⟩
      · simp only [ite_true]
        obtain ⟨e, he, heid, rest⟩ := hP it hit
        exact ⟨e, List.mem_append_left _ he, heid, rest⟩

theorem valueProv_fold (graph : EventGraph) :
    ∀ (L : EventGraph) (ctx ctx' : ReplayContext),
      ValueProv ctx.applied ctx.merge →
      L.foldlM (replayOneEvent graph) ctx = some ctx' → ValueProv ctx'.applied ctx'.merge := by
  intro L
  induction L with
  | nil =>
      intro ctx ctx' h hrun
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hrun
      subst hrun; exact h
  | cons e rest ih =>
      intro ctx ctx' h hrun
      simp only [List.foldlM_cons] at hrun
      cases hs : replayOneEvent graph ctx e with
      | none => simp [hs] at hrun
      | some c₁ =>
          rw [hs] at hrun
          exact ih c₁ ctx' (valueProv_step graph ctx c₁ e h hs) hrun

/-- Every record of a successful replay of `Z` carries the character of the
    insertion event of `Z` that created it. -/
theorem valueProv_of_replay (Z : EventGraph) (s : MergeState)
    (h : replayEgWalkerState Z = some s) :
    ∀ x ∈ s.items, ∃ e ∈ Z, e.id = x.id ∧ ∃ i, e.op = .insert i x.value := by
  unfold replayEgWalkerState at h
  cases hsch : topologicalEvents Z with
  | none => simp [hsch] at h
  | some sch =>
      cases hf : sch.foldlM (replayOneEvent Z) emptyReplayContext with
      | none => simp [hsch, hf] at h
      | some ctx =>
          simp [hsch, hf] at h
          subst h
          have := valueProv_fold Z sch emptyReplayContext ctx
            (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hf
          have happ : ctx.applied = sch := (replayFold_prefix_shape Z sch ctx hf).1
          intro x hx
          obtain ⟨e, he, rest⟩ := this x hx
          rw [happ] at he
          exact ⟨e, topologicalEvents_only_input_events Z sch e hsch he, rest⟩

/-! ## Deletion records name exactly the specification's `Deletes` targets -/

theorem insertionAtPrepareIndex_doc (items : MergeItems) (idx : Nat) (t : EventId)
    (h : insertionAtPrepareIndex items idx = some t) :
    ∃ c, (prepareTaggedDocument items)[idx]? = some (t, c) := by
  unfold insertionAtPrepareIndex at h
  cases hy : (items.filter visibleInPrepare)[idx]? with
  | none => rw [hy] at h; cases h
  | some y =>
      rw [hy] at h
      simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨y.value, ?_⟩
      unfold prepareTaggedDocument
      rw [List.getElem?_map, hy, ← h]
      rfl

/-- Along the walk, every deletion record targets the element at the
    deletion's index in the (totalized) replay of the deleter's causal past. -/
theorem delSpec_walk (X : EventGraph) (hB : RestrictsBelow X) (hvalid : StructurallyValid X)
    (sch : EventGraph) (hsch : topologicalEvents X = some sch) :
    ∀ n, n ≤ sch.length → ∀ ctx,
      (sch.take n).foldlM (replayOneEvent X) emptyReplayContext = some ctx →
      ∀ r ∈ ctx.merge.deletions, ∃ d ∈ X, ∃ idx, d.op = .delete idx ∧
        d.id = r.deletionId ∧
        ∃ c, (egWalkerReplayTotal (eventsBefore X d))[idx]? = some (r.targetId, c) := by
  intro n
  induction n with
  | zero =>
      intro _ ctx h r hr
      simp only [List.take_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      simp [emptyReplayContext, emptyMergeState] at hr
  | succ n ih =>
      intro hn ctx h r hr
      have hlt : n < sch.length := by omega
      let d := sch[n]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.foldlM_append] at h
      cases h0 : (sch.take n).foldlM (replayOneEvent X) emptyReplayContext with
      | none => rw [h0] at h; simp at h
      | some ctx0 =>
          rw [h0] at h
          simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
            List.foldlM_nil] at h
          have hstep : replayOneEvent X ctx0 d = some ctx := by
            cases hs : replayOneEvent X ctx0 d with
            | none => rw [hs] at h; simp at h
            | some c => rw [hs] at h; simp at h; rw [h]
          have hsplit : sch = sch.take n ++ d :: sch.drop (n + 1) := by simp [d]
          obtain ⟨prepared, hprep, happ, hrecs⟩ :=
            replayOneEvent_preparation_preserves_deletion_records X ctx0 ctx d hstep
          have hdX : d ∈ X := topologicalEvents_only_input_events X sch d hsch
            (List.getElem_mem hlt)
          cases hop : d.op with
          | insert index value =>
              have hsame : ctx.merge.deletions = prepared.deletions :=
                applyNewInsertion_preserves_records prepared ctx.merge d.id index value
                  (by simpa [applyNewEvent, hop] using happ)
              rw [hsame, hrecs] at hr
              exact ih (by omega) ctx0 h0 r hr
          | delete index =>
              have hrun1 : applyNewDeletion prepared d.id index = some ctx.merge := by
                simpa [applyNewEvent, hop] using happ
              obtain ⟨it, _, _, _, hdels⟩ :=
                applyNewDeletion_shape prepared ctx.merge d.id index hrun1
              rw [hdels] at hr
              rcases List.mem_cons.mp hr with hr | hr
              · subst hr
                refine ⟨d, hdX, index, hop, rfl, ?_⟩
                have htarget := applyNewDeletion_records_prepare_target prepared d.id index
                  ctx.merge hrun1
                have hhead : recordedDeletionTarget ctx.merge d.id = some it.id := by
                  unfold recordedDeletionTarget
                  rw [hdels, List.find?_cons, (eid_beq_iff _ _).mpr rfl]
                  rfl
                rw [hhead] at htarget
                obtain ⟨c, hc⟩ := insertionAtPrepareIndex_doc prepared.items index it.id
                  htarget.symm
                obtain ⟨sY, hsY, hdocY⟩ := prepare_reconstruction X hB sch (sch.take n)
                  (sch.drop (n + 1)) d ctx0 prepared hvalid hsch hsplit h0 hprep
                refine ⟨c, ?_⟩
                unfold egWalkerReplayTotal replayEgWalkerTagged
                rw [eventsBefore_eq_causalPast X hvalid.2.1, hsY]
                change (effectTaggedDocument sY.items)[index]? = _
                rw [hdocY]; exact hc
              · rw [hrecs] at hr
                exact ih (by omega) ctx0 h0 r hr

/-! ## `CorrectElements` -/

theorem event_in_schedule (X sch : EventGraph) (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (e : Event) (he : e ∈ X) : e ∈ sch := by
  obtain ⟨sel, hsel, hid⟩ := topologicalEvents_covers_event_id X sch e hsch he
  have hse : sel = e := graph_event_eq_of_id X hvalid.1 sel e
    (topologicalEvents_only_input_events X sch sel hsch hsel) he hid
  rw [← hse]; exact hsel

theorem total_entry_value (X : EventGraph) (d : Event) (idx : Nat) (t : EventId) (c : Char)
    (h : (egWalkerReplayTotal (eventsBefore X d))[idx]? = some (t, c)) :
    ∃ e ∈ eventsBefore X d, e.id = t ∧ ∃ i, e.op = .insert i c := by
  unfold egWalkerReplayTotal replayEgWalkerTagged at h
  cases hs : replayEgWalkerState (eventsBefore X d) with
  | none => rw [hs] at h; simp at h
  | some s =>
      rw [hs] at h
      change (effectTaggedDocument s.items)[idx]? = some (t, c) at h
      obtain ⟨x, hx, hxid, hxv, _⟩ :=
        effectTaggedDocument_member_origin s.items t c (List.mem_of_getElem? h)
      obtain ⟨e, he, heid, i, hop⟩ := valueProv_of_replay _ s hs x hx
      exact ⟨e, he, heid.trans hxid, i, by rw [hop, hxv]⟩

/-- **`CorrectElements`** for any successful replay of a structurally valid
    graph, assuming the restriction law. -/
theorem correctElements_of_replay (X : EventGraph) (hB : RestrictsBelow X)
    (hvalid : StructurallyValid X) (sX : MergeState)
    (hrun : replayEgWalkerState X = some sX) :
    CorrectElements egWalkerReplayTotal X (effectTaggedDocument sX.items) := by
  have hrun0 := hrun
  unfold replayEgWalkerState at hrun0
  cases hsch : topologicalEvents X with
  | none => simp [hsch] at hrun0
  | some sch =>
  cases hf : sch.foldlM (replayOneEvent X) emptyReplayContext with
  | none => simp [hsch, hf] at hrun0
  | some ctx =>
  simp [hsch, hf] at hrun0
  subst hrun0
  have happlied : ctx.applied = sch := (replayFold_prefix_shape X sch ctx hf).1
  obtain ⟨_, heff, _⟩ := walk_prefix_invariants X sch hvalid (topoOrder_of_schedule X sch hsch) sch [] []
    emptyReplayContext ctx (by simp) rfl (walkInvariant_empty X) effectInv_empty hf
  have hmat := materialised_prefix X sch hvalid (topoOrder_of_schedule X sch hsch) sch [] [] emptyReplayContext ctx (by simp)
    rfl (walkInvariant_empty X) (by refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hf
  rw [happlied] at hmat
  have hdel := delSpec_walk X hB hvalid sch hsch sch.length (Nat.le_refl _) ctx
    (by rw [List.take_length]; exact hf)
  have hprov := valueProv_of_replay X ctx.merge hrun
  have huniqX := hvalid.1
  intro id c
  constructor
  · intro hmem
    obtain ⟨x, hx, hxid, hxv, hvis⟩ := effectTaggedDocument_member_origin ctx.merge.items id c hmem
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, heid, i, hop⟩ := hprov x hx
      exact ⟨e, he, i, heid.trans hxid, by rw [hop, hxv]⟩
    · rintro ⟨d, hd, idx, hop, hget⟩
      obtain ⟨r, hr, hrid⟩ := hmat.2 d (event_in_schedule X sch hvalid hsch d hd) idx hop
      obtain ⟨d1, hd1, idx1, hop1, hd1id, c1, hget1⟩ := hdel r hr
      have hdd : d1 = d := graph_event_eq_of_id X huniqX d1 d hd1 hd (hd1id.trans hrid)
      subst hdd
      rw [hop] at hop1
      cases hop1
      rw [hget] at hget1
      have htid : r.targetId = id := (congrArg Prod.fst (Option.some.inj hget1)).symm
      exact ((heff x hx).mp hvis) r hr (htid.trans hxid.symm)
  · rintro ⟨⟨e, he, i, heid, hop⟩, hnot⟩
    obtain ⟨x, hx, hxid⟩ := hmat.1 e (event_in_schedule X sch hvalid hsch e he) i c hop
    obtain ⟨e1, he1, he1id, i1, hop1⟩ := hprov x hx
    have hee : e1 = e := graph_event_eq_of_id X huniqX e1 e he1 he (he1id.trans hxid)
    subst hee
    rw [hop] at hop1
    cases hop1
    have hvis : x.effectVisible = true := by
      apply (heff x hx).mpr
      intro r hr heq
      obtain ⟨d, hd, idx, hop2, _, c2, hget⟩ := hdel r hr
      obtain ⟨e2, he2, he2id, i2, hop3⟩ := total_entry_value X d idx r.targetId c2 hget
      have he2X : e2 ∈ X := by
        rw [eventsBefore_eq_causalPast X hvalid.2.1] at he2
        exact ((mem_causalPast X _ e2).mp he2).1
      have hee2 : e2 = e1 := graph_event_eq_of_id X huniqX e2 e1 he2X he
        (he2id.trans (heq.trans hxid))
      subst hee2
      rw [hop] at hop3
      cases hop3
      apply hnot
      refine ⟨d, hd, idx, hop2, ?_⟩
      rw [hget, heq, hxid, heid]
    unfold effectTaggedDocument
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hvis⟩, ?_⟩
    rw [hxid, heid]

/-! ## The list order -/

/-- `a` precedes `b` in the list `L`. -/
def listOrderOf (L : List EventId) (a b : EventId) : Prop :=
  ∃ i j : Nat, i < j ∧ L[i]? = some a ∧ L[j]? = some b

theorem validListOrder_of_nodup (G : EventGraph) (L : List EventId) (hnd : L.Nodup)
    (hins : ∀ a ca, Inserts G a ca → a ∈ L) : ValidListOrder G (listOrderOf L) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨i, j, hij, hi, hj⟩
    have := nodup_getElem?_inj L hnd i j a hi hj
    omega
  · rintro a b c ⟨i, j, hij, hi, hj⟩ ⟨j1, k, hjk, hj1, hk⟩
    have := nodup_getElem?_inj L hnd j j1 b hj hj1
    exact ⟨i, k, by omega, hi, hk⟩
  · intro a b ca cb ha hb hab
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hins a ca ha)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hins b cb hb)
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact Or.inl ⟨i, j, h, hi, hj⟩
    · subst h; rw [hi] at hj; exact absurd (Option.some.inj hj) hab
    · exact Or.inr ⟨j, i, h, hj, hi⟩

/-- **`RespectsListOrder`**: a restriction of the full replay respects the
    order of the full replay's record list. -/
theorem respects_of_restriction (sY sX : MergeState) (Y : EventGraph)
    (hres : RestrictsTo sY sX Y) :
    RespectsListOrder (listOrderOf (sX.items.map MergeItem.id))
      (effectTaggedDocument sY.items) := by
  have hids : sY.items.map MergeItem.id =
      (sX.items.filter (fun x => (Y.map Event.id).contains x.id)).map MergeItem.id := by
    have h := congrArg (List.map Prod.fst) hres.1
    rw [List.map_map, List.map_map] at h
    exact h
  have hsub : ((effectTaggedDocument sY.items).map Prod.fst).Sublist
      (sX.items.map MergeItem.id) := by
    unfold effectTaggedDocument
    rw [List.map_map]
    have h1 : ((sY.items.filter visibleInEffect).map
        (Prod.fst ∘ fun item => (item.id, item.value))).Sublist
        (sY.items.map MergeItem.id) := (List.filter_sublist).map _
    rw [hids] at h1
    exact h1.trans ((List.filter_sublist).map _)
  intro i j id₁ id₂ c₁ c₂ hij h₁ h₂
  exact sublist_order _ _ hsub i j id₁ id₂ hij
    (by rw [List.getElem?_map, h₁]; rfl) (by rw [List.getElem?_map, h₂]; rfl)

/-! ## Main conditional theorem -/

/-- **Per-graph strong list specification.** For a structurally valid graph `G`
    with valid edit indices, if restriction holds for every closed sub-history
    of `G`, then the body of `StrongListSpec egWalkerReplayTotal` holds at `G`.

    `egWalkerReplayTotal` is the real executable `replayEgWalkerTagged` with
    failures mapped to `[]`. By `walk_succeeds`, no replay used here fails, so
    the default is never taken. -/
theorem strongListSpecAt_of_restrictsBelow (G : EventGraph) (hvalid : StructurallyValid G)
    (hidx : ValidIndices egWalkerReplayTotal G) (hB : RestrictsBelow G) :
    ∃ order : EventId → EventId → Prop,
      ValidListOrder G order ∧
      ∀ e ∈ G,
        let history := localHistory G e
        let doc := egWalkerReplayTotal history
        CorrectElements egWalkerReplayTotal history doc ∧
        RespectsListOrder order doc ∧
        CorrectInsertionPosition e doc := by
  obtain ⟨sG, hsG⟩ := walk_succeeds G hB hvalid hidx
  have hnd : (sG.items.map MergeItem.id).Nodup :=
    replayEgWalkerState_preserves_unique_ids G sG hsG
  -- every inserted ID occurs in the final record list
  have hins : ∀ a ca, Inserts G a ca → a ∈ sG.items.map MergeItem.id := by
    intro a ca ⟨e, he, i, heid, hop⟩
    have hrun0 := hsG
    unfold replayEgWalkerState at hrun0
    cases hsch : topologicalEvents G with
    | none => simp [hsch] at hrun0
    | some sch =>
        cases hf : sch.foldlM (replayOneEvent G) emptyReplayContext with
        | none => simp [hsch, hf] at hrun0
        | some ctx =>
            simp [hsch, hf] at hrun0
            subst hrun0
            have happlied : ctx.applied = sch := (replayFold_prefix_shape G sch ctx hf).1
            have hmat := materialised_prefix G sch hvalid (topoOrder_of_schedule G sch hsch) sch [] [] emptyReplayContext ctx
              (by simp) rfl (walkInvariant_empty G)
              (by refine ⟨?_, ?_⟩ <;> intro e he <;> cases he) hf
            rw [happlied] at hmat
            obtain ⟨x, hx, hxid⟩ := hmat.1 e (event_in_schedule G sch hvalid hsch e he) i ca hop
            exact List.mem_map.mpr ⟨x, hx, hxid.trans heid⟩
  refine ⟨listOrderOf (sG.items.map MergeItem.id),
    validListOrder_of_nodup G _ hnd hins, ?_⟩
  intro e he
  have hHvalid := localHistory_structurallyValid G hvalid e he
  have hHsub : ClosedSubHistory G (localHistory G e) := by
    rw [localHistory_eq G hvalid.2.1]
    refine ⟨?_, hHvalid.1, hHvalid.2.1⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; exact he
    · exact ((mem_causalPast G _ y).mp h).1
  obtain ⟨sH, hsH, hres⟩ := hB G (localHistory G e) sG (closedSub_refl G hvalid) hHsub hsG
  have hHvalid' : StructurallyValid (localHistory G e) :=
    closedSub_structurallyValid G _ hvalid hHsub
  have hdoc : egWalkerReplayTotal (localHistory G e) = effectTaggedDocument sH.items := by
    unfold egWalkerReplayTotal replayEgWalkerTagged
    rw [hsH]; rfl
  show CorrectElements egWalkerReplayTotal (localHistory G e)
      (egWalkerReplayTotal (localHistory G e)) ∧
    RespectsListOrder (listOrderOf (sG.items.map MergeItem.id))
      (egWalkerReplayTotal (localHistory G e)) ∧
    CorrectInsertionPosition e (egWalkerReplayTotal (localHistory G e))
  rw [hdoc]
  refine ⟨correctElements_of_replay _ (restrictsBelow_mono G _ hB hHsub) hHvalid' sH hsH,
    respects_of_restriction sH sG _ hres, ?_⟩
  exact executable_correct_insertion_position G hvalid e he _
    (by unfold replayEgWalkerTagged; rw [hsH]; rfl)

/-- **The strong list specification for the executable Eg-walker replay,
    assuming the restriction law (B2).** (Statement unchanged; the proof now
    goes through the local form `RestrictsBelow`.) -/
theorem egWalker_strong_list_spec_of_restriction (hB : RestrictionLaw) :
    StrongListSpec egWalkerReplayTotal := by
  intro G hG
  exact strongListSpecAt_of_restrictsBelow G hG.1 hG.2 (restrictsBelow_of_law hB G hG.1)

end EgWalker
