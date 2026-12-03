import EgWalker.Proofs.Interleaving.ForwardTyping

/-!
# Backward typing produces left-child chains

**Backward step.** `b.parents = [a.id]`, `a` inserts at index `i`, and `b`
inserts at `i`, directly before `a`'s character. Then `b`'s record has
`rightParent = a` (`backward_step_record`), so `b` is a left child of `a`.

Ingredients:
* `scan_le_present` (`ScanBlocks`): the scan never places a record past a present record.
* `ids_sublist_persist`: relative record order is preserved by every later step.
* the restriction law relates `a`'s prepare document (its causal past) and `b`'s
  (`a`'s local history). They agree before index `i`, so `b`'s left neighbour is
  `originLeft a`.
* No record present for `b` lies between that neighbour and `a`. It would be in `a`'s
  version, so `a`'s scan would have stopped before it.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Record order is preserved -/

theorem ids_sublist_persist (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s) :
    ∀ (post pre : EventGraph) (c c' : ReplayContext), s = pre ++ post →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some c →
      post.foldlM (replayOneEvent G) c = some c' →
      (c.merge.items.map MergeItem.id).Sublist (c'.merge.items.map MergeItem.id) := by
  intro post
  induction post with
  | nil =>
      intro pre c c' _ _ h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact List.Sublist.refl _
  | cons e post ih =>
      intro pre c c' hs hr h
      simp only [List.foldlM_cons] at h
      cases hstep : replayOneEvent G c e with
      | none => rw [hstep] at h; cases h
      | some c1 =>
          rw [hstep] at h
          have h1 := ids_sublist_step G s hvalid ht pre post e c c1 (by rw [hs]) hr hstep
          have hr1 : (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c1 := by
            rw [List.foldlM_append, hr]; simp [hstep]
          exact h1.trans (ih (pre ++ [e]) c1 c' (by rw [hs]; simp) hr1 h)

/-! ## `Before` along sublists -/

theorem before_of_sublist {l l' : List EventId} {x y : EventId} (hs : l.Sublist l')
    (h : Before l x y) : Before l' x y := by
  obtain ⟨A, B, rfl, hx, hy⟩ := h
  obtain ⟨A', B', rfl, hA, hB⟩ := List.append_sublist_iff.mp hs
  exact ⟨A', B', rfl, hA.subset hx, hB.subset hy⟩

theorem before_total {l : List EventId} {x y : EventId} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    Before l x y ∨ Before l y x := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with hy | hy
  · right; exact ⟨l1, x :: l2, rfl, hy, List.mem_cons_self ..⟩
  · rcases List.mem_cons.mp hy with h | hy
    · exact absurd h.symm hxy
    · left; exact ⟨l1 ++ [x], l2, by simp, by simp, hy⟩

theorem before_asymm {l : List EventId} {x y : EventId} (hnd : l.Nodup)
    (h1 : Before l x y) (h2 : Before l y x) : False := by
  obtain ⟨A, B, rfl, hxA, hyB⟩ := h1
  obtain ⟨A', B', he, hyA', hxB'⟩ := h2
  rcases List.append_eq_append_iff.mp he with ⟨t, hA', hB⟩ | ⟨t, hA, hB'⟩
  · -- `A' = A ++ t`: then `x ∈ A` and `x ∈ B'`, with `B = t ++ B'`
    exact (List.nodup_append.mp hnd).2.2 x hxA x (by rw [hB]; exact List.mem_append_right _ hxB') rfl
  · -- `A = A' ++ t`: then `y ∈ A'` and `y ∈ B`, with `A = A' ++ t`
    exact (List.nodup_append.mp hnd).2.2 y (by rw [hA]; exact List.mem_append_left _ hyA') y hyB rfl

/-- Relative order transfers from a list to any nodup sublist containing both. -/
theorem before_of_sublist_back {l l' : List EventId} {x y : EventId} (hs : l.Sublist l')
    (hnd : l'.Nodup) (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (h : Before l' x y) : Before l x y := by
  rcases before_total hx hy hxy with h1 | h1
  · exact h1
  · exact absurd (before_asymm hnd h (before_of_sublist hs h1)) id

/-! ## The prepare documents of `a` and `b` agree before `a` -/

/-- Document of records given as (ID, value) pairs, visible unless a deletion targets them. -/
def docOf (pvs : List (EventId × Char)) (D : List RecordedDeletion) : List (EventId × Char) :=
  pvs.filter (fun p => D.all (fun r => r.targetId != p.1))

theorem effect_eq_docOf (D : List RecordedDeletion) : ∀ (l : MergeItems),
    (∀ x ∈ l, (x.effectVisible = true ↔ ∀ r ∈ D, r.targetId ≠ x.id)) →
    effectTaggedDocument l = docOf (l.map itemPV) D := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x r ih =>
      intro h
      have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x (List.mem_cons_self ..)
      have hb : (D.all (fun r => r.targetId != x.id)) = x.effectVisible := by
        apply Bool.eq_iff_iff.mpr
        rw [hx, List.all_eq_true]
        constructor
        · intro hh rr hrr he; exact (bne_eid_iff _ _).mp (hh rr hrr) he
        · intro hh rr hrr; exact (bne_eid_iff _ _).mpr (hh rr hrr)
      unfold effectTaggedDocument at hr ⊢
      unfold docOf at hr ⊢
      simp only [List.map_cons, List.filter_cons, visibleInEffect]
      rw [show (D.all (fun r => r.targetId != (itemPV x).1)) = x.effectVisible from hb]
      by_cases hv : x.effectVisible = true
      · simp [hv, hr, itemPV]
      · simp [hv, hr]

theorem docOf_filter (pvs : List (EventId × Char)) (D : List RecordedDeletion)
    (q : EventId × Char → Bool) : docOf (pvs.filter q) D = (docOf pvs D).filter q := by
  unfold docOf; rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr; intro x _; cases q x <;> simp

/-- Filtering out a unique element at index `i` does not change earlier entries. -/
theorem filter_prefix_eq (l : List (EventId × Char)) (a : EventId) (i : Nat) (p : EventId × Char)
    (hp : l[i]? = some p) (hpa : p.1 = a) (hnd : (l.map Prod.fst).Nodup) :
    ∀ k, k < i → (l.filter (fun x => x.1 != a))[k]? = l[k]? := by
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hp; cases hp
  have hsplit : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have htake : (l.take i).filter (fun x => x.1 != a) = l.take i := by
    apply List.filter_eq_self.mpr
    intro x hx
    have hne : x.1 ≠ a := by
      intro he
      rw [hsplit, List.map_append] at hnd
      have hpd : p ∈ l.drop i := by
        rw [List.mem_iff_getElem?]; exact ⟨0, by rw [List.getElem?_drop]; simpa using hp⟩
      exact (List.nodup_append.mp hnd).2.2 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) p.1
        (List.mem_map.mpr ⟨p, hpd, rfl⟩) (by rw [he, hpa])
    exact (bne_eid_iff _ _).mpr hne
  intro k hk
  rw [hsplit, List.filter_append, htake]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]

/-- **`a`'s causal-past document and its local-history document agree before
    `a`'s index.** -/
theorem past_doc_prefix (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) (a : Event) (ha : a ∈ G)
    (i : Nat) (va : Char) (hopa : a.op = .insert i va) :
    ∃ s1 s2, replayEgWalkerState (causalPast G a.parents) = some s1 ∧
      replayEgWalkerState (localHistory G a) = some s2 ∧
      (effectTaggedDocument s2.items)[i]? = some (a.id, va) ∧
      ∀ k, k < i → (effectTaggedDocument s1.items)[k]? = (effectTaggedDocument s2.items)[k]? := by
  have ht := topoOrder_of_schedule G sch hsch
  have hG : replayEgWalkerState G = some c.merge := by
    unfold replayEgWalkerState; simp only [hsch, Option.bind_eq_bind, Option.bind_some]
    have : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext = some c := hf
    rw [this]; rfl
  have h1 := causalPast_closedSub G hvalid a.parents
  have h2 := localHistory_closedSub G hvalid a ha
  obtain ⟨s1, hs1, hpv1, hd1⟩ := restrictionLaw_holds G _ c.merge hvalid h1 hG
  obtain ⟨s2, hs2, hpv2, hd2⟩ := restrictionLaw_holds G _ c.merge hvalid h2 hG
  refine ⟨s1, s2, hs1, hs2, ?_, ?_⟩
  · exact executable_correct_insertion_position G hvalid a ha (effectTaggedDocument s2.items)
      (by unfold replayEgWalkerTagged; rw [hs2]; rfl) i va hopa
  · -- final-state invariants
    obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G sch hvalid ht sch [] [] emptyReplayContext c
      (by simp) rfl (walkInvariant_empty G) effectInv_empty hf
    simp only [List.nil_append] at happ
    have haS : a ∈ sch := (mem_schedule_iff G sch hvalid hsch a).mpr ha
    have hnotdel : ∀ r ∈ c.merge.deletions, r.deletionId ≠ a.id := by
      intro r hr he
      obtain ⟨d, hd, hdid, j, hdop⟩ := hinv.pctx.dels r hr
      rw [happ] at hd
      have : d = a := graph_event_eq_of_id sch ht.nodup d a hd haS (hdid.trans he)
      subst this; rw [hopa] at hdop; cases hdop
    have hnotself : a.id ∉ causalClosureIds G a.parents := by
      intro hm
      have := posIn_lt_of_pv G sch hvalid ht a haS a.id hm
      omega
    have hY2 : (localHistory G a).map Event.id = a.id :: (causalPast G a.parents).map Event.id := by
      rw [localHistory_eq G hvalid.2.1]; rfl
    have hcont : ∀ z, ((localHistory G a).map Event.id).contains z =
        ((z == a.id) || ((causalPast G a.parents).map Event.id).contains z) := by
      intro z; rw [hY2]; simp [List.contains_cons]
    -- the deletion sets coincide
    have hD : ∀ r, r ∈ s1.deletions ↔ r ∈ s2.deletions := by
      intro r
      rw [hd1, hd2, hcont]
      constructor
      · rintro ⟨hr, hc⟩; exact ⟨hr, by simp [hc]⟩
      · rintro ⟨hr, hc⟩
        refine ⟨hr, ?_⟩
        have hne := hnotdel r hr
        have : (r.deletionId == a.id) = false := by
          cases hb : (r.deletionId == a.id)
          · rfl
          · exact absurd ((eid_beq_iff _ _).mp hb) hne
        simpa [this] using hc
    have he1 := replay_effectInv _ (closedSub_structurallyValid G _ hvalid h1) s1 hs1
    have he2 := replay_effectInv _ (closedSub_structurallyValid G _ hvalid h2) s2 hs2
    have hdoc1 := effect_eq_docOf s2.deletions s1.items (fun x hx => by
      rw [he1 x hx]; constructor
      · intro hh rr hrr; exact hh rr ((hD rr).mpr hrr)
      · intro hh rr hrr; exact hh rr ((hD rr).mp hrr))
    have hdoc2 := effect_eq_docOf s2.deletions s2.items (fun x hx => he2 x hx)
    -- the record lists: the past is the local history without `a`
    have hpv : s1.items.map itemPV = (s2.items.map itemPV).filter (fun p => p.1 != a.id) := by
      rw [hpv1, hpv2, List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp, itemPV]
      rw [hcont]
      by_cases hxa : x.id = a.id
      · have hn : ((causalPast G a.parents).map Event.id).contains x.id = false := by
          cases hc : ((causalPast G a.parents).map Event.id).contains x.id
          · rfl
          · exfalso
            obtain ⟨z, hz, hzid⟩ := List.mem_map.mp (mem_of_contains hc)
            apply hnotself; rw [← hxa, ← hzid]; exact ((mem_causalPast G _ z).mp hz).2
        have h1 : (x.id != a.id) = false := by
          cases h : (x.id != a.id)
          · rfl
          · exact absurd hxa ((bne_eid_iff _ _).mp h)
        rw [hn, h1]; simp
      · have hb : (x.id == a.id) = false := by
          cases h : (x.id == a.id)
          · rfl
          · exact absurd ((eid_beq_iff _ _).mp h) hxa
        rw [hb, (bne_eid_iff _ _).mpr hxa]; simp
    have hrel : effectTaggedDocument s1.items =
        (effectTaggedDocument s2.items).filter (fun p => p.1 != a.id) := by
      rw [hdoc1, hdoc2, hpv, docOf_filter]
    -- nodup of the local-history document
    have hnd2 : ((effectTaggedDocument s2.items).map Prod.fst).Nodup := by
      have hu : (s2.items.map MergeItem.id).Nodup := by
        have hu0 : (c.merge.items.map MergeItem.id).Nodup :=
          unique_merge_ids_fold G sch emptyReplayContext c empty_unique_merge_ids hf
        have e : s2.items.map MergeItem.id = (c.merge.items.filter
            (fun x => ((localHistory G a).map Event.id).contains x.id)).map MergeItem.id := by
          have := congrArg (List.map Prod.fst) hpv2
          simp only [List.map_map] at this
          exact this
        rw [e]; exact hu0.sublist ((List.filter_sublist).map _)
      unfold effectTaggedDocument
      rw [List.map_map]
      exact hu.sublist ((List.filter_sublist).map _)
    intro k hk
    rw [hrel]
    exact filter_prefix_eq _ a.id i (a.id, va)
      (executable_correct_insertion_position G hvalid a ha (effectTaggedDocument s2.items)
        (by unfold replayEgWalkerTagged; rw [hs2]; rfl) i va hopa) rfl hnd2 k hk

/-! ## Helpers for the backward step -/

/-- `keys_persist` for a segment followed by an arbitrary tail. -/
theorem keys_persist_tail (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s) :
    ∀ (post pre tail : EventGraph) (c c' : ReplayContext), s = pre ++ post ++ tail →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some c →
      post.foldlM (replayOneEvent G) c = some c' →
      ∀ k ∈ keysOf c.merge.items, k ∈ keysOf c'.merge.items := by
  intro post
  induction post with
  | nil =>
      intro pre tail c c' _ _ h k hk
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact hk
  | cons e post ih =>
      intro pre tail c c' hs hr h k hk
      simp only [List.foldlM_cons] at h
      cases hstep : replayOneEvent G c e with
      | none => rw [hstep] at h; cases h
      | some c1 =>
          rw [hstep] at h
          have hk1 := keys_mono_step G s hvalid ht pre (post ++ tail) e c c1 (by rw [hs]; simp)
            hr hstep k hk
          have hr1 : (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c1 := by
            rw [List.foldlM_append, hr]; simp [hstep]
          exact ih (pre ++ [e]) tail c1 c' (by rw [hs]; simp) hr1 h k hk1

theorem ids_sublist_persist_tail (G s : EventGraph) (hvalid : StructurallyValid G)
    (ht : TopoOrder G s) :
    ∀ (post pre tail : EventGraph) (c c' : ReplayContext), s = pre ++ post ++ tail →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some c →
      post.foldlM (replayOneEvent G) c = some c' →
      (c.merge.items.map MergeItem.id).Sublist (c'.merge.items.map MergeItem.id) := by
  intro post
  induction post with
  | nil =>
      intro pre tail c c' _ _ h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact List.Sublist.refl _
  | cons e post ih =>
      intro pre tail c c' hs hr h
      simp only [List.foldlM_cons] at h
      cases hstep : replayOneEvent G c e with
      | none => rw [hstep] at h; cases h
      | some c1 =>
          rw [hstep] at h
          have h1 := ids_sublist_step G s hvalid ht pre (post ++ tail) e c c1 (by rw [hs]; simp) hr hstep
          have hr1 : (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c1 := by
            rw [List.foldlM_append, hr]; simp [hstep]
          exact h1.trans (ih (pre ++ [e]) tail c1 c' (by rw [hs]; simp) hr1 h)

theorem step_insert_key (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (pre' post' : EventGraph) (e : Event) (c c' : ReplayContext) (hs : s = pre' ++ e :: post')
    (hr : pre'.foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hstep : replayOneEvent G c e = some c') (i : Nat) (v : Char) (hop : e.op = .insert i v) :
    ∃ x ∈ c'.merge.items, x.id = e.id := by
  have hm := walk_step_forward G s pre' post' e c c' hvalid ht hs hr hstep
  have hm' : applyNewInsertion (stepState G c e) e.id i v = some c'.merge := by
    simpa [applyNewEvent, hop] using hm
  obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
  have hgle := (prepareGapIndex_spec _ _ _ hgap).1
  have hd := scanInsertionGap_le _ (newRecord (stepState G c e).items e.id v gap) gap hgle
  exact ⟨newRecord (stepState G c e).items e.id v gap,
    by rw [hitems, insertIdx_take_drop _ _ _ hd]; simp, rfl⟩

/-- Every insertion event of a replayed prefix has a record. -/
theorem insert_record_prefix (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (pre0 rest0 : EventGraph) (hs : s = pre0 ++ rest0) (c0 : ReplayContext)
    (hr : pre0.foldlM (replayOneEvent G) emptyReplayContext = some c0) (e : Event) (he : e ∈ pre0)
    (i : Nat) (v : Char) (hop : e.op = .insert i v) : e.id ∈ c0.merge.items.map MergeItem.id := by
  obtain ⟨p1, p2, hp⟩ := List.append_of_mem he
  obtain ⟨c1, c1', h1, hstep, h2⟩ := split_replay G pre0 c0 hr p1 p2 e hp
  have hs' : s = p1 ++ e :: (p2 ++ rest0) := by rw [hs, hp]; simp
  obtain ⟨x, hx, hxid⟩ := step_insert_key G s hvalid ht p1 (p2 ++ rest0) e c1 c1' hs' h1 hstep i v hop
  have hr' : (p1 ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c1' := by
    rw [List.foldlM_append, h1]; simp [hstep]
  have hk := keys_persist_tail G s hvalid ht p2 (p1 ++ [e]) rest0 c1' c0 (by rw [hs']; simp) hr' h2 _
    ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hyk⟩ := (mem_keysOf _ _).mp hk
  exact List.mem_map.mpr ⟨y, hy, (congrArg Prod.fst hyk).trans hxid⟩

theorem mem_pre_of_posIn (pre post : EventGraph) (b a : Event)
    (hnd : ((pre ++ b :: post).map Event.id).Nodup) (ha : a ∈ pre ++ b :: post)
    (hlt : posIn ((pre ++ b :: post).map Event.id) a.id < posIn ((pre ++ b :: post).map Event.id) b.id) :
    a ∈ pre := by
  rcases List.mem_append.mp ha with h | h
  · exact h
  · exfalso
    simp only [List.map_append, List.map_cons] at hnd hlt
    have hb : b.id ∉ pre.map Event.id := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_cons_self ..) rfl
    have ha' : a.id ∉ pre.map Event.id := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map.mpr ⟨a, h, rfl⟩) rfl
    rw [posIn_not_mem _ _ _ hb, posIn_not_mem _ _ _ ha', posIn_self] at hlt
    omega

theorem before_of_split {l A B : List EventId} {x y : EventId} (h : l = A ++ B) (hx : x ∈ A)
    (hy : y ∈ B) : Before l x y := ⟨A, B, h, hx, hy⟩

/-! ## The backward step -/

/-- **Backward typing step.** If `b`'s only parent is `a` and `b` inserts at
    `a`'s own index (directly before `a`'s character), then `b`'s record has
    `rightParent = a`: `b` is a left child of `a`. -/
theorem backward_step_record (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (cF : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some cF)
    (pre post : EventGraph) (a b : Event) (hs : sch = pre ++ b :: post) (ctx ctx' : ReplayContext)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hstep : replayOneEvent G ctx b = some ctx') (ha : a ∈ G) (hpar : b.parents = [a.id])
    (i : Nat) (va vb : Char) (hopa : a.op = .insert i va) (hopb : b.op = .insert i vb) :
    ∃ x ∈ ctx'.merge.items, x.id = b.id ∧ x.rightParent = some a.id := by
  have ht := topoOrder_of_schedule G sch hsch
  have hG : replayEgWalkerState G = some cF.merge := by
    unfold replayEgWalkerState; simp only [hsch, Option.bind_eq_bind, Option.bind_some]
    have : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext = some cF := hf
    rw [this]; rfl
  have haS : a ∈ sch := (mem_schedule_iff G sch hvalid hsch a).mpr ha
  have hbS : b ∈ sch := by rw [hs]; simp
  have haPV : a.id ∈ parentVersionIds G b := by
    show a.id ∈ causalClosureIds G b.parents
    rw [hpar]; exact frontier_mem_causalClosureIds G [a.id] a.id (by simp)
  -- `a` is replayed before `b`
  have haPre : a ∈ pre := by
    have hlt := posIn_lt_of_pv G sch hvalid ht b hbS a.id haPV
    rw [hs] at hlt haS
    exact mem_pre_of_posIn pre post b a (by rw [← hs]; exact ht.nodup) haS hlt
  obtain ⟨preA, mid, hpre⟩ := List.append_of_mem haPre
  have hsA : sch = preA ++ a :: (mid ++ b :: post) := by rw [hs, hpre]; simp
  obtain ⟨ctxA, ctxA', hrA, hstepA, hmid⟩ := split_replay G pre ctx hr preA mid a hpre
  -- the step of `a`
  have hmA := walk_step_forward G sch preA (mid ++ b :: post) a ctxA ctxA' hvalid ht hsA hrA hstepA
  have hmA' : applyNewInsertion (stepState G ctxA a) a.id i va = some ctxA'.merge := by
    simpa [applyNewEvent, hopa] using hmA
  obtain ⟨gapA, hgapA, hitemsA, _⟩ := applyNewInsertion_record _ _ _ _ _ hmA'
  have hgleA := (prepareGapIndex_spec _ _ _ hgapA).1
  have hdA := scanInsertionGap_le _ (newRecord (stepState G ctxA a).items a.id va gapA) gapA hgleA
  -- the step of `b`
  have hm := walk_step_forward G sch pre post b ctx ctx' hvalid ht hs hr hstep
  have hm' : applyNewInsertion (stepState G ctx b) b.id i vb = some ctx'.merge := by
    simpa [applyNewEvent, hopb] using hm
  obtain ⟨gapB, hgapB, hitemsB, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
  have hgleB := (prepareGapIndex_spec _ _ _ hgapB).1
  have hdB := scanInsertionGap_le _ (newRecord (stepState G ctx b).items b.id vb gapB) gapB hgleB
  -- prepare documents
  obtain ⟨sYa, hsYa, hdocA⟩ := prepare_reconstruction G (restrictsBelow_of_valid G hvalid) sch preA
    (mid ++ b :: post) a ctxA (stepState G ctxA a) hvalid hsch hsA hrA
    (walk_prepare_exists G sch preA (mid ++ b :: post) a ctxA hvalid ht hsA hrA)
  obtain ⟨sYb, hsYb, hdocB⟩ := prepare_reconstruction G (restrictsBelow_of_valid G hvalid) sch pre
    post b ctx (stepState G ctx b) hvalid hsch hs hr (walk_prepare_exists G sch pre post b ctx hvalid ht hs hr)
  rw [hpar] at hsYb
  obtain ⟨s1, s2, hs1, hs2, hcip, hprefix⟩ := past_doc_prefix G hvalid sch hsch cF hf a ha i va hopa
  rw [hsYa] at hs1; cases hs1
  -- `b`'s prepare document is `a`'s local-history document
  have hids : ∀ x : EventId, x ∈ (causalPast G [a.id]).map Event.id ↔
      x ∈ (localHistory G a).map Event.id := by
    intro x
    rw [localHistory_eq G hvalid.2.1]
    simp only [List.mem_map, List.map_cons, List.mem_cons, mem_causalPast]
    constructor
    · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
      rcases (closure_single G hvalid a ha z.id).mp hzc with h | h
      · left; exact h
      · right; exact ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro (h | ⟨z, ⟨hz, hzc⟩, rfl⟩)
      · exact ⟨a, ⟨ha, (closure_single G hvalid a ha a.id).mpr (Or.inl rfl)⟩, h.symm⟩
      · exact ⟨z, ⟨hz, (closure_single G hvalid a ha z.id).mpr (Or.inr hzc)⟩, rfl⟩
  obtain ⟨t1, t2, ht1, ht2, hdoc12⟩ := same_doc_of_same_ids G _ _ hvalid cF.merge hG
    (causalPast_closedSub G hvalid [a.id]) (localHistory_closedSub G hvalid a ha) hids
  rw [hsYb] at ht1; cases ht1
  rw [hs2] at ht2; cases ht2
  have hPB : prepareTaggedDocument (stepState G ctx b).items = effectTaggedDocument s2.items := by
    rw [← hdocB, hdoc12]
  have hPA : ∀ k, k < i → (prepareTaggedDocument (stepState G ctxA a).items)[k]? =
      (prepareTaggedDocument (stepState G ctx b).items)[k]? := by
    intro k hk; rw [← hdocA, hPB]; exact hprefix k hk
  -- the gaps and left origins agree
  have hgapcase : (gapB = 0 ∧ gapA = 0) ∨ (gapB ≠ 0 ∧ gapA ≠ 0 ∧ ∃ ya yb,
      (stepState G ctxA a).items[gapA - 1]? = some ya ∧
      (stepState G ctx b).items[gapB - 1]? = some yb ∧ ya.id = yb.id) := by
    cases i with
    | zero => exact Or.inl ⟨gap_zero_of_idx_zero _ _ hgapB, gap_zero_of_idx_zero _ _ hgapA⟩
    | succ j =>
        obtain ⟨hg0, yb, hyb, hydb⟩ := gap_entry _ j gapB hgapB
        obtain ⟨hg0', ya, hya, hyda⟩ := gap_entry _ j gapA hgapA
        have := hPA j (by omega)
        rw [hyda, hydb] at this
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact Or.inr ⟨hg0, hg0', ya, yb, hya, hyb, this.1⟩
  have hleft : (insertOrigins (stepState G ctx b).items gapB).1 =
      (insertOrigins (stepState G ctxA a).items gapA).1 := by
    rcases hgapcase with ⟨h0, h0'⟩ | ⟨hg0, hg0', ya, yb, hya, hyb, hab⟩
    · subst h0; subst h0'; simp [insertOrigins]
    · simp [insertOrigins, hg0, hg0', hyb, hya, hab]
  -- `a`'s record in `b`'s prepared state
  let nA := newRecord (stepState G ctxA a).items a.id va gapA
  have hnA : nA ∈ ctxA'.merge.items := by
    rw [hitemsA, insertIdx_take_drop _ _ _ hdA]; simp [nA]
  have hrA' : (preA ++ [a]).foldlM (replayOneEvent G) emptyReplayContext = some ctxA' := by
    rw [List.foldlM_append, hrA]; simp [hstepA]
  have hkey := keys_persist_tail G sch hvalid ht mid (preA ++ [a]) (b :: post) ctxA' ctx
    (by rw [hsA]; simp) hrA' hmid _ ((mem_keysOf _ _).mpr ⟨nA, hnA, rfl⟩)
  rw [← keysOf_stepState G ctx b] at hkey
  obtain ⟨ra, hra, hrak⟩ := (mem_keysOf _ _).mp hkey
  simp only [Prod.mk.injEq] at hrak
  obtain ⟨hraid, hraol, _⟩ := hrak
  replace hraid : ra.id = a.id := hraid
  have hcntPos : ∀ (P : EventGraph) (c0 : ReplayContext) (e : Event) (x : MergeItem),
      x ∈ (stepState G c0 e).items → x.id ∈ parentVersionIds G e → x.prepareCount > 0 := by
    intro _ c0 e x hx hxV
    obtain ⟨x', _, hid', _, _, hc'⟩ := mem_normalize _ _ _ x hx
    rw [hc']; unfold expectedCountOf; rw [contains_of_mem (hid' ▸ hxV)]; simp only [ite_true]; omega
  have hcntV : ∀ (c0 : ReplayContext) (e : Event) (x : MergeItem),
      x ∈ (stepState G c0 e).items → x.prepareCount > 0 → x.id ∈ parentVersionIds G e := by
    intro c0 e x hx hpos
    obtain ⟨x', _, hid', _, _, hc'⟩ := mem_normalize _ _ _ x hx
    rw [hc'] at hpos; unfold expectedCountOf at hpos
    cases hc : (parentVersionIds G e).contains x'.id
    · rw [hc] at hpos; simp at hpos
    · rw [hid']; exact mem_of_contains hc
  have hracnt : ra.prepareCount > 0 := hcntPos [] ctx b ra hra (by rw [hraid]; exact haPV)
  have hu : UniqueMergeIds ctx.merge.items :=
    unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
  have hndB : ((stepState G ctx b).items.map MergeItem.id).Nodup := by
    unfold stepState normalizeItems; rw [List.map_map]; exact hu
  -- `ra` lies after the gap
  have hraDrop : ra ∈ (stepState G ctx b).items.drop gapB := by
    have hra0 := hra
    rw [← List.take_append_drop gapB (stepState G ctx b).items] at hra0
    rcases List.mem_append.mp hra0 with hT | hD
    · exfalso
      have hcipB : (prepareTaggedDocument (stepState G ctx b).items)[i]? = some (a.id, va) := by
        rw [hPB]; exact hcip
      unfold prepareTaggedDocument at hcipB
      rw [List.getElem?_map] at hcipB
      cases hF : ((stepState G ctx b).items.filter visibleInPrepare)[i]? with
      | none => rw [hF] at hcipB; cases hcipB
      | some x =>
          rw [hF] at hcipB
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcipB
          have hxF := List.mem_of_getElem? hF
          have hxP := (List.mem_filter.mp hxF).1
          have hxra : x = ra := nodup_map_inj MergeItem.id _ hndB x hxP ra hra (hcipB.1.trans hraid.symm)
          subst hxra
          have hvis := (List.mem_filter.mp hxF).2
          have hcount := (prepareGapIndex_spec _ _ _ hgapB).2
          have hFsplit : (stepState G ctx b).items.filter visibleInPrepare =
              ((stepState G ctx b).items.take gapB).filter visibleInPrepare ++
                ((stepState G ctx b).items.drop gapB).filter visibleInPrepare := by
            rw [← List.filter_append, List.take_append_drop]
          have hx1 : x ∈ ((stepState G ctx b).items.take gapB).filter visibleInPrepare :=
            List.mem_filter.mpr ⟨hT, hvis⟩
          obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx1
          have hndF : (((stepState G ctx b).items.filter visibleInPrepare).map MergeItem.id).Nodup :=
            hndB.sublist ((List.filter_sublist).map _)
          have hFj : ((stepState G ctx b).items.filter visibleInPrepare)[j]? = some x := by
            rw [hFsplit, List.getElem?_append_left hj]; rw [List.getElem?_eq_getElem hj, hjx]
          have hji : j = i := by
            have hjl : j < ((stepState G ctx b).items.filter visibleInPrepare).length := by
              rw [hFsplit, List.length_append]; omega
            have hil : i < ((stepState G ctx b).items.filter visibleInPrepare).length := by
              rcases Nat.lt_or_ge i ((stepState G ctx b).items.filter visibleInPrepare).length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hF; cases hF
            exact (List.Nodup.getElem?_inj hjl (nodup_of_map MergeItem.id _ hndF)).mp
              (hFj.trans hF.symm)
          rw [hcount] at hj; omega
    · exact hD
  -- the first present record after the gap
  obtain ⟨y, hy⟩ : ∃ y, ((stepState G ctx b).items.drop gapB).find?
      (fun it => decide (it.prepareCount > 0)) = some y := by
    cases h : ((stepState G ctx b).items.drop gapB).find? (fun it => decide (it.prepareCount > 0)) with
    | none => exact absurd (by simpa using hracnt) (List.find?_eq_none.mp h ra hraDrop)
    | some y => exact ⟨y, rfl⟩
  obtain ⟨hyp, as, bs, hsplitD, has⟩ := List.find?_eq_some_iff_append.mp hy
  have hyP : y ∈ (stepState G ctx b).items := List.mem_of_mem_drop (by rw [hsplitD]; simp)
  have hyra : y = ra := by
    apply Classical.byContradiction
    intro hne
    have hypos : y.prepareCount > 0 := by simpa using hyp
    have hyV := hcntV ctx b y hyP hypos
    have hyV' : y.id ∈ causalClosureIds G [a.id] := by
      have : parentVersionIds G b = causalClosureIds G b.parents := rfl
      rw [this, hpar] at hyV; exact hyV
    rcases (closure_single G hvalid a ha y.id).mp hyV' with hya | hyPa
    · exact hne (nodup_map_inj MergeItem.id _ hndB y hyP ra hra (hya.trans hraid.symm))
    · -- `ra` comes after `y`
      have hraB : ra ∈ bs := by
        have : ra ∈ as ++ y :: bs := by rw [← hsplitD]; exact hraDrop
        rcases List.mem_append.mp this with h | h
        · have := has ra h; simp at this; omega
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hne
          · exact h
      have hPBsplit : (stepState G ctx b).items.map MergeItem.id =
          ((stepState G ctx b).items.take gapB ++ as ++ [y]).map MergeItem.id ++ bs.map MergeItem.id := by
        conv => lhs; rw [← List.take_append_drop gapB (stepState G ctx b).items, hsplitD]
        simp
      have hbefYA : Before ((stepState G ctx b).items.map MergeItem.id) y.id a.id :=
        before_of_split hPBsplit (by simp) (by rw [← hraid]; exact List.mem_map.mpr ⟨ra, hraB, rfl⟩)
      -- `y`'s record already existed when `a` was integrated
      obtain ⟨_, _, happ⟩ := walk_prefix_invariants G sch hvalid ht pre [] (b :: post)
        emptyReplayContext ctx (by rw [hs]; simp) rfl (walkInvariant_empty G) effectInv_empty hr
      obtain ⟨hinvC, _, _⟩ := walk_prefix_invariants G sch hvalid ht pre [] (b :: post)
        emptyReplayContext ctx (by rw [hs]; simp) rfl (walkInvariant_empty G) effectInv_empty hr
      simp only [List.nil_append] at happ
      obtain ⟨y', hy', hyid', _, _, _⟩ := mem_normalize _ _ _ y hyP
      obtain ⟨ey, hey, heyid, iy, vy, heyop⟩ := hinvC.pctx.prov y' hy'
      rw [happ] at hey
      have heyS : ey ∈ sch := by rw [hs]; exact List.mem_append_left _ hey
      have heyPV : ey.id ∈ parentVersionIds G a := by rw [heyid, ← hyid']; exact hyPa
      have heyPre : ey ∈ preA := by
        have hlt := posIn_lt_of_pv G sch hvalid ht a haS ey.id heyPV
        rw [hsA] at hlt heyS
        exact mem_pre_of_posIn preA (mid ++ b :: post) a ey (by rw [← hsA]; exact ht.nodup) heyS hlt
      have hyA : y.id ∈ (stepState G ctxA a).items.map MergeItem.id := by
        have := insert_record_prefix G sch hvalid ht preA (a :: (mid ++ b :: post)) hsA ctxA hrA ey
          heyPre iy vy heyop
        have hS : (stepState G ctxA a).items.map MergeItem.id = ctxA.merge.items.map MergeItem.id := by
          unfold stepState normalizeItems; rw [List.map_map]; rfl
        rw [hS, hyid', ← heyid]; exact this
      -- transfer the order to the state just after `a`
      have hsubA : (ctxA'.merge.items.map MergeItem.id).Sublist
          ((stepState G ctx b).items.map MergeItem.id) := by
        have h1 := ids_sublist_persist_tail G sch hvalid ht mid (preA ++ [a]) (b :: post) ctxA' ctx
          (by rw [hsA]; simp) hrA' hmid
        have hS : (stepState G ctx b).items.map MergeItem.id = ctx.merge.items.map MergeItem.id := by
          unfold stepState normalizeItems; rw [List.map_map]; rfl
        rw [hS]; exact h1
      have hA'ids : ctxA'.merge.items.map MergeItem.id =
          ((stepState G ctxA a).items.take (scanInsertionGap (stepState G ctxA a).items nA gapA)).map MergeItem.id ++
            a.id :: ((stepState G ctxA a).items.drop (scanInsertionGap (stepState G ctxA a).items nA gapA)).map MergeItem.id := by
        rw [hitemsA, insertIdx_take_drop _ _ _ hdA]; simp [nA, newRecord]
      have hPAsubA' : ((stepState G ctxA a).items.map MergeItem.id).Sublist (ctxA'.merge.items.map MergeItem.id) := by
        rw [hitemsA, map_insertIdx' _ _ _ _ hdA]
        exact sublist_insertIdx _ _ _ (by simpa using hdA)
      have hndA' : (ctxA'.merge.items.map MergeItem.id).Nodup := hndB.sublist hsubA
      have hyA' : y.id ∈ ctxA'.merge.items.map MergeItem.id := hPAsubA'.subset hyA
      have haA' : a.id ∈ ctxA'.merge.items.map MergeItem.id := by rw [hA'ids]; simp
      have hyne : y.id ≠ a.id := by
        intro he; exact hne (nodup_map_inj MergeItem.id _ hndB y hyP ra hra (he.trans hraid.symm))
      have hbefA' := before_of_sublist_back hsubA hndB hyA' haA' hyne hbefYA
      -- so `y` lies before `a`'s insertion point in `a`'s prepared list
      generalize hdAeq : scanInsertionGap (stepState G ctxA a).items nA gapA = dA at hA'ids hdA
      have hyTake : y.id ∈ ((stepState G ctxA a).items.take dA).map MergeItem.id := by
        have hyA0 := hyA
        rw [← List.take_append_drop dA (stepState G ctxA a).items, List.map_append] at hyA0
        rcases List.mem_append.mp hyA0 with h | h
        · exact h
        · exfalso
          exact before_asymm hndA' hbefA'
            (before_of_split (A := ((stepState G ctxA a).items.take dA).map MergeItem.id ++ [a.id])
              (B := ((stepState G ctxA a).items.drop dA).map MergeItem.id) (by rw [hA'ids]; simp)
              (by simp) h)
      obtain ⟨yr, hyr, hyrid⟩ := List.mem_map.mp hyTake
      obtain ⟨ky, hky, hkyr⟩ := List.getElem_of_mem hyr
      have hkyd : ky < dA := by
        have := List.length_take_le dA (stepState G ctxA a).items; simp at hky; omega
      have hkyP : (stepState G ctxA a).items[ky]? = some yr := by
        rw [← hkyr, List.getElem_take]; exact List.getElem?_eq_getElem _
      -- and after `a`'s left origin
      have hkyg : gapA ≤ ky := by
        rcases hgapcase with ⟨_, h0'⟩ | ⟨hg0, hg0', ya, yb, hya, hyb, hab⟩
        · omega
        · apply Classical.byContradiction
          intro hlt
          have hltB : gapB - 1 < (stepState G ctx b).items.length := by omega
          have hybP : yb ∈ (stepState G ctx b).items.take gapB := by
            rw [List.getElem?_eq_getElem hltB] at hyb
            simp only [Option.some.injEq] at hyb
            rw [← hyb]; exact List.mem_iff_getElem.mpr ⟨gapB - 1, by simp; omega, by simp⟩
          have hbefLY : Before ((stepState G ctx b).items.map MergeItem.id) yb.id y.id :=
            before_of_split (A := ((stepState G ctx b).items.take gapB).map MergeItem.id)
              (B := (as ++ y :: bs).map MergeItem.id)
              (by rw [← List.map_append, ← hsplitD, List.take_append_drop])
              (List.mem_map.mpr ⟨yb, hybP, rfl⟩) (by simp)
          have hltA : gapA - 1 < (stepState G ctxA a).items.length := by omega
          have hyaA : ya.id ∈ (stepState G ctxA a).items.map MergeItem.id :=
            List.mem_map.mpr ⟨ya, List.mem_of_getElem? hya, rfl⟩
          have hlA' : yb.id ∈ ctxA'.merge.items.map MergeItem.id := by
            rw [← hab]; exact hPAsubA'.subset hyaA
          have hlyne : yb.id ≠ y.id := by
            intro he
            obtain ⟨A0, B0, hAB, h1, h2⟩ := hbefLY
            rw [hAB] at hndB
            exact (List.nodup_append.mp hndB).2.2 _ h1 _ h2 (he.symm ▸ rfl)
          have hbefLYA := before_of_sublist_back hsubA hndB hlA' hyA' hlyne hbefLY
          -- in `a`'s prepared list, `y` (index `ky < gapA - 1`, or equal) precedes `ya`
          have hky' : ky < gapA - 1 ∨ ky = gapA - 1 := by omega
          rcases hky' with hk | hk
          · have hsplitA : (stepState G ctxA a).items.map MergeItem.id =
                ((stepState G ctxA a).items.take (gapA - 1)).map MergeItem.id ++
                  ((stepState G ctxA a).items.drop (gapA - 1)).map MergeItem.id := by
              rw [← List.map_append, List.take_append_drop]
            have hyT : y.id ∈ ((stepState G ctxA a).items.take (gapA - 1)).map MergeItem.id := by
              rw [← hyrid]
              exact List.mem_map.mpr ⟨yr, List.mem_iff_getElem?.mpr ⟨ky, by
                rw [List.getElem?_take]; simp [hk, hkyP]⟩, rfl⟩
            have hlD : yb.id ∈ ((stepState G ctxA a).items.drop (gapA - 1)).map MergeItem.id := by
              rw [← hab]
              exact List.mem_map.mpr ⟨ya, List.mem_iff_getElem?.mpr ⟨0, by
                rw [List.getElem?_drop]; simpa using hya⟩, rfl⟩
            exact before_asymm hndA' hbefLYA
              (before_of_sublist hPAsubA' (before_of_split hsplitA hyT hlD))
          · subst hk
            rw [hkyP] at hya
            cases hya
            exact hlyne (by rw [← hab, ← hyrid])
      -- `yr` is present in `a`'s version, so `a`'s scan stops at or before it
      have hyrV : yr.id ∈ parentVersionIds G a := by rw [hyrid]; exact hyPa
      have hyrpos := hcntPos [] ctxA a yr (List.mem_of_getElem? hkyP) hyrV
      have := scan_le_present (stepState G ctxA a).items nA gapA ky yr hkyg hkyP (by omega)
      rw [hdAeq] at this
      omega
  -- conclusion
  refine ⟨newRecord (stepState G ctx b).items b.id vb gapB, ?_, rfl, ?_⟩
  · rw [hitemsB, insertIdx_take_drop _ _ _ hdB]; simp
  · show insertionRightParent (stepState G ctx b).items gapB
      (insertOrigins (stepState G ctx b).items gapB).1 = some a.id
    unfold insertionRightParent firstPresentAfter
    rw [hy, hyra]
    simp only
    have : (ra.originLeft == (insertOrigins (stepState G ctx b).items gapB).1) = true := by
      rw [hleft, hraol]; exact (opt_eid_beq_iff _ _).mpr rfl
    rw [ite_eq_left this, hraid]

/-! ## Typed passages: each step forward or backward -/

/-- A typed passage: each event's only parent is the previous one, and it
    inserts directly after (forward) or directly before (backward) the
    previous character. -/
def TypedPassage : List Event → Prop
  | [] => True
  | [e] => ∃ i v, e.op = .insert i v
  | a :: b :: rest => b.parents = [a.id] ∧
      (∃ i va vb, a.op = .insert i va ∧ (b.op = .insert (i + 1) vb ∨ b.op = .insert i vb)) ∧
      TypedPassage (b :: rest)

theorem typedPassage_insert : ∀ (P : List Event), TypedPassage P → ∀ e ∈ P, ∃ i v, e.op = .insert i v := by
  intro P
  induction P with
  | nil => intro _ e he; simp at he
  | cons a rest ih =>
      intro h e he
      cases rest with
      | nil => simp at he; subst he; exact h
      | cons b rest' =>
          obtain ⟨_, ⟨i, va, vb, hia, _⟩, h'⟩ := h
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨i, va, hia⟩
          · exact ih h' e he

theorem forwardPassage_typed : ∀ (P : List Event), ForwardPassage P → TypedPassage P := by
  intro P
  induction P with
  | nil => intro _; trivial
  | cons a rest ih =>
      intro h
      cases rest with
      | nil => exact h
      | cons b rest' =>
          obtain ⟨hp, ⟨i, va, vb, hia, hib⟩, h'⟩ := h
          exact ⟨hp, ⟨i, va, vb, hia, Or.inl hib⟩, ih h'⟩

/-- **Typed passages are tree chains** in the final record list. -/
theorem typedPassage_treeChain (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) :
    ∀ (P : List Event), TypedPassage P → (∀ e ∈ P, e ∈ G) →
      TreeChain (OLf c.merge.items) (RPf c.merge.items) (P.map Event.id) := by
  have ht := topoOrder_of_schedule G sch hsch
  have hnd : (c.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G sch emptyReplayContext c empty_unique_merge_ids hf
  have hG : replayEgWalkerState G = some c.merge := by
    unfold replayEgWalkerState; simp only [hsch, Option.bind_eq_bind, Option.bind_some]
    have : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext = some c := hf
    rw [this]; rfl
  intro P
  induction P with
  | nil => intro _ _; trivial
  | cons a rest ih =>
      intro hP hPG
      cases rest with
      | nil => trivial
      | cons b rest' =>
          obtain ⟨hpar, ⟨i, va, vb, hia, hib⟩, hP'⟩ := hP
          refine ⟨?_, ih hP' (fun e he => hPG e (List.mem_cons_of_mem _ he))⟩
          have hbG := hPG b (by simp)
          have haG := hPG a (by simp)
          obtain ⟨pre, post, hs⟩ :=
            List.append_of_mem ((mem_schedule_iff G sch hvalid hsch b).mpr hbG)
          obtain ⟨ctx, ctx', hr, hstep, hpost⟩ := split_replay G sch c hf pre post b hs
          have hr' : (pre ++ [b]).foldlM (replayOneEvent G) emptyReplayContext = some ctx' := by
            rw [List.foldlM_append, hr]; simp [hstep]
          -- the record of `b` and its persistence
          have persist : ∀ x ∈ ctx'.merge.items, x.id = b.id →
              RPf c.merge.items b.id = x.rightParent ∧ OLf c.merge.items b.id = x.originLeft := by
            intro x hx hxid
            have hk := keys_persist G sch hvalid ht post (pre ++ [b]) ctx' c (by rw [hs]; simp) hr' hpost
              _ ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
            obtain ⟨y, hy, hyk⟩ := (mem_keysOf _ _).mp hk
            simp only [Prod.mk.injEq] at hyk
            obtain ⟨hyid, hyol, hyrp⟩ := hyk
            unfold OLf RPf
            rw [← hxid, ← hyid, itemOf_mem _ hnd y hy, hyrp, hyol]
            exact ⟨rfl, rfl⟩
          show treePar (OLf c.merge.items) (RPf c.merge.items) b.id = some a.id
          rcases hib with hib | hib
          · obtain ⟨x, hx, hxid, hxol, hxrp⟩ := forward_step_record G hvalid c.merge hG sch hsch pre
              post a b hs ctx ctx' hr hstep haG hpar i va vb hia hib
            obtain ⟨h1, h2⟩ := persist x hx hxid
            unfold treePar; rw [h1, hxrp]; simp only; rw [h2, hxol]
          · obtain ⟨x, hx, hxid, hxrp⟩ := backward_step_record G hvalid sch hsch c hf pre post a b hs
              ctx ctx' hr hstep haG hpar i va vb hia hib
            obtain ⟨h1, _⟩ := persist x hx hxid
            unfold treePar; rw [h1, hxrp]

/-- **Concurrent typed passages are not interleaved** (each step forward or
    backward), in the global record order and in the visible document. It
    suffices that the two *first* characters are concurrent. Contiguity is not
    claimed: later edits may insert inside a passage. -/
theorem concurrent_typed_passages_nonInterleaved (G : EventGraph) (hvalid : StructurallyValid G)
    (s : MergeState) (hs : replayEgWalkerState G = some s) (p q : Event) (P Q : List Event)
    (hP : TypedPassage (p :: P)) (hQ : TypedPassage (q :: Q))
    (hPG : ∀ e ∈ p :: P, e ∈ G) (hQG : ∀ e ∈ q :: Q, e ∈ G) (hpq : p.id ≠ q.id)
    (hconc : ∀ e ∈ G, (e.id = p.id → q.id ∉ parentVersionIds G e) ∧
      (e.id = q.id → p.id ∉ parentVersionIds G e)) :
    NonInterleaved (s.items.map MergeItem.id) ((p :: P).map Event.id) ((q :: Q).map Event.id) ∧
      NonInterleaved (effectTaggedDocument s.items |>.map Prod.fst)
        ((p :: P).map Event.id) ((q :: Q).map Event.id) := by
  have hs0 := hs
  unfold replayEgWalkerState at hs0
  cases hsch : topologicalEvents G with
  | none => simp [hsch] at hs0
  | some sch =>
      cases hf : sch.foldlM (fun ctx event => replayOneEvent G ctx event) emptyReplayContext with
      | none => simp [hsch, hf] at hs0
      | some c =>
          simp [hsch, hf] at hs0
          subst hs0
          have hf' : sch.foldlM (replayOneEvent G) emptyReplayContext = some c := hf
          have hmem : ∀ (R : List Event), TypedPassage R → (∀ e ∈ R, e ∈ G) →
              ∀ y ∈ R.map Event.id, y ∈ c.merge.items.map MergeItem.id := by
            intro R hR hRG y hy
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
            obtain ⟨i, v, hop⟩ := typedPassage_insert R hR e he
            exact insert_record_final G hvalid sch hsch c hf' e (hRG e he) i v hop
          exact concurrent_passages_nonInterleaved G hvalid c.merge hs p.id q.id
            (P.map Event.id) (Q.map Event.id)
            (typedPassage_treeChain G hvalid sch hsch c hf' (p :: P) hP hPG)
            (typedPassage_treeChain G hvalid sch hsch c hf' (q :: Q) hQ hQG)
            (hmem _ hP hPG) (hmem _ hQ hQG) hpq hconc

end EgWalker
