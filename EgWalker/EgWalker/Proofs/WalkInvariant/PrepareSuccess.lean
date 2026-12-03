import EgWalker.Proofs.Spec.InsertionPosition

/-!
# Preparation never fails on reachable contexts

The executable `retreat*`/`advance*` functions have guards (`prepareCount`
must be 1, 0, ≥ 2, > 0, the record must exist, …). We prove that at every
position of the real walk over a structurally valid graph, all guards hold,
so `prepareForEvent` succeeds. Together with the count invariant this means
the only way the executable replay can fail is an invalid edit index.

Causal facts used:
* retreating an insertion: every recorded deleter of it that is in the old
  version is a causal descendant, hence later in `applied`, hence retreated
  earlier (the retreat list is reverse-topological);
* retreating a deletion: its target is a causal ancestor, hence earlier in
  `applied`, hence not yet retreated, and still in the version;
* advancing an insertion: it is absent from the current version;
* advancing a deletion: its target is an ancestor, so it is either in the
  retained part of the old version or was advanced earlier.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Additional invariants: every applied event is materialised -/

/-- Every applied insertion has a record, and every applied deletion has a
    deletion record. -/
def Materialised (applied : EventGraph) (s : MergeState) : Prop :=
  (∀ e ∈ applied, ∀ i v, e.op = .insert i v → ∃ x ∈ s.items, x.id = e.id) ∧
  (∀ e ∈ applied, ∀ i, e.op = .delete i → ∃ r ∈ s.deletions, r.deletionId = e.id)

theorem map_replace_ids_back (s s' : MergeState) (it : MergeItem) (c : Nat)
    (hitems : s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x)) :
    ∀ x ∈ s.items, ∃ y ∈ s'.items, y.id = x.id := by
  intro x hx
  refine ⟨if x.id == it.id then { it with prepareCount := c } else x, ?_, ?_⟩
  · rw [hitems]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · cases hb : x.id == it.id
    · simp
    · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb).symm

theorem findMergeItem_exists (items : MergeItems) (id : EventId)
    (h : ∃ x ∈ items, x.id = id) : ∃ it, findMergeItem items id = some it := by
  obtain ⟨x, hx, hxid⟩ := h
  unfold findMergeItem
  cases hf : items.find? (fun item => item.id == id) with
  | some it => exact ⟨it, rfl⟩
  | none =>
      have := List.find?_eq_none.mp hf x hx
      rw [(eid_beq_iff _ _).mpr hxid] at this
      exact absurd rfl this

theorem recordedDeletionTarget_exists (s : MergeState) (hu : UniqueRecordedDeletionIds s)
    (r : RecordedDeletion) (hr : r ∈ s.deletions) :
    recordedDeletionTarget s r.deletionId = some r.targetId := by
  unfold recordedDeletionTarget
  cases hf : s.deletions.find? (fun d => d.deletionId == r.deletionId) with
  | none =>
      have := List.find?_eq_none.mp hf r hr
      rw [(eid_beq_iff _ _).mpr rfl] at this
      exact absurd rfl this
  | some r' =>
      have hr' : r' ∈ s.deletions := List.mem_of_find?_eq_some hf
      have hp := List.find?_some (p := fun d : RecordedDeletion => d.deletionId == r.deletionId) hf
      have hid : r'.deletionId = r.deletionId := (eid_beq_iff _ _).mp hp
      have : r' = r := nodup_map_inj RecordedDeletion.deletionId s.deletions hu r' hr' r hr hid
      subst this; rfl

theorem replaceMergeItem_some (items : MergeItems) (it : MergeItem) (hit : it ∈ items)
    (newItem : MergeItem) (hid : newItem.id = it.id) :
    replaceMergeItem items newItem =
      some (items.map (fun x => if x.id == newItem.id then newItem else x)) := by
  unfold replaceMergeItem
  have : items.any (fun item => item.id == newItem.id) = true :=
    List.any_eq_true.mpr ⟨it, hit, by rw [hid]; exact (eid_beq_iff _ _).mpr rfl⟩
  rw [ite_eq_left this]

/-! ## Single-step success -/

theorem retreat_insertion_succeeds (s : MergeState) (cur : List EventId) (e : Event)
    (i : Nat) (v : Char) (hop : e.op = .insert i v)
    (hmatch : PrepareStateMatchesVersion s cur) (hin : cur.contains e.id = true)
    (hitem : ∃ x ∈ s.items, x.id = e.id)
    (hnone : ∀ r ∈ s.deletions, r.targetId = e.id → cur.contains r.deletionId = false) :
    ∃ s', retreatAppliedEvent s e = some s' := by
  obtain ⟨it, hf⟩ := findMergeItem_exists s.items e.id hitem
  have hitid : it.id = e.id := findMergeItem_some_id _ _ _ hf
  have hitmem := mem_of_findMergeItem _ _ _ hf
  have hcount : it.prepareCount = 1 := by
    rw [hmatch it hitmem]
    unfold expectedPrepareCount
    rw [hitid, hin]
    simp only [ite_true]
    rw [filter_length_zero_of]
    intro r hr
    cases ht : r.targetId == e.id
    · simp
    · rw [hnone r hr ((eid_beq_iff _ _).mp ht)]; rfl
  unfold retreatAppliedEvent retreatInsertion
  rw [hop]
  simp only [hf, Option.bind_eq_bind, Option.bind_some, hcount, beq_self_eq_true, ite_true]
  rw [replaceMergeItem_some s.items it hitmem { it with prepareCount := 0 } rfl]
  simp

theorem retreat_deletion_succeeds (s : MergeState) (cur : List EventId) (e : Event)
    (i : Nat) (hop : e.op = .delete i)
    (hmatch : PrepareStateMatchesVersion s cur) (hin : cur.contains e.id = true)
    (hu : UniqueRecordedDeletionIds s) (htargets : DeletionTargetsAllocated s)
    (r : RecordedDeletion) (hr : r ∈ s.deletions) (hrid : r.deletionId = e.id)
    (htin : cur.contains r.targetId = true) :
    ∃ s', retreatAppliedEvent s e = some s' := by
  have hlook := recordedDeletionTarget_exists s hu r hr
  rw [hrid] at hlook
  obtain ⟨x, hx, hxid⟩ := htargets r hr
  obtain ⟨it, hf⟩ := findMergeItem_exists s.items r.targetId ⟨x, hx, hxid⟩
  have hitid : it.id = r.targetId := findMergeItem_some_id _ _ _ hf
  have hitmem := mem_of_findMergeItem _ _ _ hf
  have hcount : it.prepareCount ≥ 2 := by
    rw [hmatch it hitmem]
    unfold expectedPrepareCount
    rw [hitid, htin]
    simp only [ite_true]
    have : r ∈ s.deletions.filter (fun d => cur.contains d.deletionId && (d.targetId == r.targetId)) :=
      List.mem_filter.mpr ⟨hr, by rw [hrid, hin, (eid_beq_iff _ _).mpr rfl]; rfl⟩
    have := List.length_pos_of_mem this
    omega
  unfold retreatAppliedEvent retreatRecordedDeletion retreatDeletion
  rw [hop]
  simp only [hlook, hf, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left hcount, replaceMergeItem_some s.items it hitmem
    { it with prepareCount := it.prepareCount - 1 } rfl]
  simp

theorem advance_insertion_succeeds (s : MergeState) (cur : List EventId) (e : Event)
    (i : Nat) (v : Char) (hop : e.op = .insert i v)
    (hmatch : PrepareStateMatchesVersion s cur) (hout : cur.contains e.id = false)
    (hitem : ∃ x ∈ s.items, x.id = e.id) :
    ∃ s', advanceAppliedEvent s e = some s' := by
  obtain ⟨it, hf⟩ := findMergeItem_exists s.items e.id hitem
  have hitid : it.id = e.id := findMergeItem_some_id _ _ _ hf
  have hitmem := mem_of_findMergeItem _ _ _ hf
  have hcount : it.prepareCount = 0 := by
    rw [hmatch it hitmem]
    unfold expectedPrepareCount
    rw [hitid, hout]
    rfl
  unfold advanceAppliedEvent advanceInsertion
  rw [hop]
  simp only [hf, Option.bind_eq_bind, Option.bind_some, hcount, beq_self_eq_true, ite_true]
  rw [replaceMergeItem_some s.items it hitmem { it with prepareCount := 1 } rfl]
  simp

theorem advance_deletion_succeeds (s : MergeState) (cur : List EventId) (e : Event)
    (i : Nat) (hop : e.op = .delete i)
    (hmatch : PrepareStateMatchesVersion s cur)
    (hu : UniqueRecordedDeletionIds s) (htargets : DeletionTargetsAllocated s)
    (r : RecordedDeletion) (hr : r ∈ s.deletions) (hrid : r.deletionId = e.id)
    (htin : cur.contains r.targetId = true) :
    ∃ s', advanceAppliedEvent s e = some s' := by
  have hlook := recordedDeletionTarget_exists s hu r hr
  rw [hrid] at hlook
  obtain ⟨x, hx, hxid⟩ := htargets r hr
  obtain ⟨it, hf⟩ := findMergeItem_exists s.items r.targetId ⟨x, hx, hxid⟩
  have hitid : it.id = r.targetId := findMergeItem_some_id _ _ _ hf
  have hitmem := mem_of_findMergeItem _ _ _ hf
  have hcount : it.prepareCount > 0 := by
    rw [hmatch it hitmem]
    unfold expectedPrepareCount
    rw [hitid, htin]
    simp only [ite_true]
    omega
  unfold advanceAppliedEvent advanceRecordedDeletion advanceDeletion
  rw [hop]
  simp only [hlook, hf, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left hcount, replaceMergeItem_some s.items it hitmem
    { it with prepareCount := it.prepareCount + 1 } rfl]
  simp

/-! ## Fold success -/

/-- State facts preserved by every prepare step. -/
structure PrepFacts (applied : EventGraph) (s : MergeState) : Prop where
  pctx : PrepCtx applied s
  targets : DeletionTargetsAllocated s
  mat : Materialised applied s

theorem PrepFacts.step {applied s s'} (h : PrepFacts applied s)
    (it : MergeItem) (c : Nat)
    (hitems : s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x))
    (hdel : s'.deletions = s.deletions) : PrepFacts applied s' where
  pctx := h.pctx.of_sameShape (map_replace_sameShape s s' it c hitems hdel)
  targets := by
    intro r hr
    rw [hdel] at hr
    obtain ⟨x, hx, hxid⟩ := h.targets r hr
    obtain ⟨y, hy, hyid⟩ := map_replace_ids_back s s' it c hitems x hx
    exact ⟨y, hy, hyid.trans hxid⟩
  mat := by
    refine ⟨?_, ?_⟩
    · intro e he i v hop
      obtain ⟨x, hx, hxid⟩ := h.mat.1 e he i v hop
      obtain ⟨y, hy, hyid⟩ := map_replace_ids_back s s' it c hitems x hx
      exact ⟨y, hy, hyid.trans hxid⟩
    · intro e he i hop
      rw [hdel]; exact h.mat.2 e he i hop

theorem retreat_fold_succeeds (applied : EventGraph) :
    ∀ (L : EventGraph) (s : MergeState) (cur : List EventId),
      (∀ e ∈ L, e ∈ applied) → (L.map Event.id).Nodup →
      (∀ e ∈ L, cur.contains e.id = true) →
      PrepFacts applied s → PrepareStateMatchesVersion s cur →
      (∀ pre e post, L = pre ++ e :: post →
        (∀ i v, e.op = .insert i v → ∀ r ∈ s.deletions, r.targetId = e.id →
          cur.contains r.deletionId = false ∨ r.deletionId ∈ pre.map Event.id) ∧
        (∀ i, e.op = .delete i → ∀ r ∈ s.deletions, r.deletionId = e.id →
          cur.contains r.targetId = true ∧ r.targetId ∉ pre.map Event.id)) →
      ∃ s', L.foldlM retreatAppliedEvent s = some s' := by
  intro L
  induction L with
  | nil => intro s _ _ _ _ _ _ _; exact ⟨s, rfl⟩
  | cons e rest ih =>
      intro s cur hsub hnd hin hf hmatch hpos
      have he := hsub e (List.mem_cons_self ..)
      have hein := hin e (List.mem_cons_self ..)
      have hhead := hpos [] e rest rfl
      -- the head step succeeds
      have hstep : ∃ s₁, retreatAppliedEvent s e = some s₁ := by
        cases hop : e.op with
        | insert i v =>
            apply retreat_insertion_succeeds s cur e i v hop hmatch hein
              (hf.mat.1 e he i v hop)
            intro r hr ht
            rcases hhead.1 i v hop r hr ht with h | h
            · exact h
            · cases h
        | delete i =>
            obtain ⟨r, hr, hrid⟩ := hf.mat.2 e he i hop
            exact retreat_deletion_succeeds s cur e i hop hmatch hein hf.pctx.uniqDel
              hf.targets r hr hrid (hhead.2 i hop r hr hrid).1
      obtain ⟨s₁, hs₁⟩ := hstep
      obtain ⟨it, _, c, hitems, hdel⟩ := retreatAppliedEvent_map_form s s₁ e hs₁
      have hf₁ := hf.step it c hitems hdel
      have hmatch₁ : PrepareStateMatchesVersion s₁ (cur.filter (fun y => !(y == e.id))) := by
        cases hop : e.op with
        | insert i v =>
            exact (retreat_insertion_step applied s s₁ cur e i v he hop hf.pctx hmatch hein hs₁).1
        | delete i =>
            exact (retreat_deletion_step applied s s₁ cur e i he hop hf.pctx hmatch hein hs₁).1
      rw [List.map_cons, List.nodup_cons] at hnd
      have hne : ∀ e' ∈ rest, e'.id ≠ e.id :=
        fun e' he' h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
      obtain ⟨s', hs'⟩ := ih s₁ (cur.filter (fun y => !(y == e.id)))
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hnd.2
        (fun e' he' => by
          rw [contains_filter, hin e' (List.mem_cons_of_mem _ he'), beq_eq_decide_eid]
          simp [hne e' he'])
        hf₁ hmatch₁
        (by
          intro pre e' post hsplit
          have h := hpos (e :: pre) e' post (by rw [hsplit]; rfl)
          rw [hdel]
          refine ⟨?_, ?_⟩
          · intro i v hop r hr ht
            rcases h.1 i v hop r hr ht with h' | h'
            · left; rw [contains_filter, h']; rfl
            · rcases List.mem_cons.mp h' with h'' | h''
              · left; rw [contains_filter, h'', beq_eq_decide_eid]; simp
              · right; exact h''
          · intro i hop r hr hrid
            obtain ⟨h1, h2⟩ := h.2 i hop r hr hrid
            refine ⟨?_, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩
            rw [contains_filter, h1, beq_eq_decide_eid]
            have : r.targetId ≠ e.id := fun heq => h2 (heq ▸ List.mem_cons_self ..)
            simp [this])
      refine ⟨s', ?_⟩
      simp only [List.foldlM_cons, hs₁]
      exact hs'

theorem advance_fold_succeeds (applied : EventGraph) :
    ∀ (L : EventGraph) (s : MergeState) (cur : List EventId),
      (∀ e ∈ L, e ∈ applied) → (L.map Event.id).Nodup →
      (∀ e ∈ L, cur.contains e.id = false) →
      PrepFacts applied s → PrepareStateMatchesVersion s cur →
      (∀ pre e post, L = pre ++ e :: post →
        (∀ i v, e.op = .insert i v → ∀ r ∈ s.deletions, r.targetId = e.id →
          cur.contains r.deletionId = false ∧ r.deletionId ∉ pre.map Event.id) ∧
        (∀ i, e.op = .delete i → ∀ r ∈ s.deletions, r.deletionId = e.id →
          cur.contains r.targetId = true ∨ r.targetId ∈ pre.map Event.id)) →
      ∃ s', L.foldlM advanceAppliedEvent s = some s' := by
  intro L
  induction L with
  | nil => intro s _ _ _ _ _ _ _; exact ⟨s, rfl⟩
  | cons e rest ih =>
      intro s cur hsub hnd hout hf hmatch hpos
      have he := hsub e (List.mem_cons_self ..)
      have heout := hout e (List.mem_cons_self ..)
      have hhead := hpos [] e rest rfl
      have hstep : ∃ s₁, advanceAppliedEvent s e = some s₁ := by
        cases hop : e.op with
        | insert i v =>
            exact advance_insertion_succeeds s cur e i v hop hmatch heout (hf.mat.1 e he i v hop)
        | delete i =>
            obtain ⟨r, hr, hrid⟩ := hf.mat.2 e he i hop
            rcases hhead.2 i hop r hr hrid with h | h
            · exact advance_deletion_succeeds s cur e i hop hmatch hf.pctx.uniqDel hf.targets
                r hr hrid h
            · cases h
      obtain ⟨s₁, hs₁⟩ := hstep
      obtain ⟨it, _, c, hitems, hdel⟩ := advanceAppliedEvent_map_form s s₁ e hs₁
      have hf₁ := hf.step it c hitems hdel
      have hmatch₁ : PrepareStateMatchesVersion s₁ (e.id :: cur) := by
        cases hop : e.op with
        | insert i v =>
            exact (advance_insertion_step applied s s₁ cur e i v he hop hf.pctx hmatch heout
              (fun r hr ht => (hhead.1 i v hop r hr ht).1) hs₁).1
        | delete i =>
            exact (advance_deletion_step applied s s₁ cur e i he hop hf.pctx hmatch heout hs₁).1
      rw [List.map_cons, List.nodup_cons] at hnd
      have hne : ∀ e' ∈ rest, e'.id ≠ e.id :=
        fun e' he' h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
      obtain ⟨s', hs'⟩ := ih s₁ (e.id :: cur)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hnd.2
        (fun e' he' => by
          rw [contains_cons_eid, hout e' (List.mem_cons_of_mem _ he')]
          simp [hne e' he'])
        hf₁ hmatch₁
        (by
          intro pre e' post hsplit
          have h := hpos (e :: pre) e' post (by rw [hsplit]; rfl)
          rw [hdel]
          refine ⟨?_, ?_⟩
          · intro i v hop r hr ht
            obtain ⟨h1, h2⟩ := h.1 i v hop r hr ht
            refine ⟨?_, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩
            rw [contains_cons_eid, h1]
            have : r.deletionId ≠ e.id := fun heq => h2 (heq ▸ List.mem_cons_self ..)
            simp [this]
          · intro i hop r hr hrid
            rcases h.2 i hop r hr hrid with h' | h'
            · left; rw [contains_cons_eid, h']; simp
            · rcases List.mem_cons.mp h' with h'' | h''
              · left; rw [contains_cons_eid, h'']; simp
              · right; exact h'')
      refine ⟨s', ?_⟩
      simp only [List.foldlM_cons, hs₁]
      exact hs'

end EgWalker
