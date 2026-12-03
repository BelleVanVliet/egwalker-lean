import EgWalker.Proofs.Clearing.SequentialClearing

/-!
# Full tombstone clearing when post-critical insertions are causally ordered

This generalizes `cleared_document_eq_sequential`. After the clearing point,
every *insertion* must have every earlier scheduled insertion in its causal
past. Deletions may be concurrent with anything. Retreat and advance then
happen, but every insertion's prepare state still contains every record, so
the insertion scan never reads `rightParent`.

Retreat/advance commutes with removing old tombstones
(`changePrepareVersion_dropState`). It also respects equality up to
`rightParent`, provided the deletion logs agree on every post-critical
deletion (`LRel`).

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Count updates ignore `rightParent` -/

/-- Find a record, check its count, and replace its count. -/
def countOp (c : Nat → Bool) (g : Nat → Nat) (L : MergeItems) (id : EventId) : Option MergeItems := do
  let item <- findMergeItem L id
  if c item.prepareCount then replaceMergeItem L { item with prepareCount := g item.prepareCount }
  else none

theorem countOp_erase (c : Nat → Bool) (g : Nat → Nat) (L : MergeItems) (id : EventId) :
    (countOp c g L id).map eraseRPs = countOp c g (eraseRPs L) id := by
  unfold countOp
  rw [findMergeItem_erase]
  cases findMergeItem L id with
  | none => rfl
  | some it =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
      show (if c it.prepareCount = true then _ else none).map eraseRPs =
        if c (eraseRP it).prepareCount = true then _ else none
      by_cases hc : c it.prepareCount = true
      · have hc' : c (eraseRP it).prepareCount = true := hc
        rw [ite_eq_left hc, ite_eq_left hc', replaceMergeItem_erase]; rfl
      · have hc' : ¬ c (eraseRP it).prepareCount = true := hc
        rw [ite_eq_right hc, ite_eq_right hc']; rfl

theorem countOp_congr (c : Nat → Bool) (g : Nat → Nat) (L1 L2 : MergeItems)
    (h : eraseRPs L1 = eraseRPs L2) (id : EventId) :
    (countOp c g L1 id).map eraseRPs = (countOp c g L2 id).map eraseRPs := by
  rw [countOp_erase, countOp_erase, h]

theorem retreatInsertion_countOp (L : MergeItems) (id : EventId) :
    retreatInsertion L id = countOp (fun n => n == 1) (fun _ => 0) L id := rfl
theorem advanceInsertion_countOp (L : MergeItems) (id : EventId) :
    advanceInsertion L id = countOp (fun n => n == 0) (fun _ => 1) L id := rfl
theorem retreatDeletion_countOp (L : MergeItems) (id : EventId) :
    retreatDeletion L id = countOp (fun n => decide (n ≥ 2)) (fun n => n - 1) L id := by
  unfold retreatDeletion countOp; simp
theorem advanceDeletion_countOp (L : MergeItems) (id : EventId) :
    advanceDeletion L id = countOp (fun n => decide (n > 0)) (fun n => n + 1) L id := by
  unfold advanceDeletion countOp; simp

/-! ## States related up to `rightParent` and old deletions -/

/-- Equal up to `rightParent`, with deletion logs agreeing outside `P`. -/
def LRel (P : List EventId) (s1 s2 : MergeState) : Prop :=
  eraseRPs s1.items = eraseRPs s2.items ∧
    ∀ id, id ∉ P → recordedDeletionTarget s1 id = recordedDeletionTarget s2 id

theorem lrel_of_items (P : List EventId) (s1 s2 s1' s2' : MergeState) (h : LRel P s1 s2)
    (hi : eraseRPs s1'.items = eraseRPs s2'.items) (hd1 : s1'.deletions = s1.deletions)
    (hd2 : s2'.deletions = s2.deletions) : LRel P s1' s2' := by
  refine ⟨hi, fun id hid => ?_⟩
  unfold recordedDeletionTarget
  rw [hd1, hd2]
  exact h.2 id hid

/-- One count update on related item lists. -/
theorem countOp_rel (c : Nat → Bool) (g : Nat → Nat) (L1 L2 L2' : MergeItems)
    (h : eraseRPs L1 = eraseRPs L2) (id : EventId) (h2 : countOp c g L2 id = some L2') :
    ∃ L1', countOp c g L1 id = some L1' ∧ eraseRPs L1' = eraseRPs L2' := by
  have := countOp_congr c g L1 L2 h id
  rw [h2] at this
  cases h1 : countOp c g L1 id with
  | none => rw [h1] at this; cases this
  | some L1' =>
      rw [h1] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact ⟨L1', rfl, this⟩

theorem retreatApplied_rel (P : List EventId) (s1 s2 s2' : MergeState) (e : Event) (h : LRel P s1 s2)
    (he : e.id ∉ P) (h2 : retreatAppliedEvent s2 e = some s2') :
    ∃ s1', retreatAppliedEvent s1 e = some s1' ∧ LRel P s1' s2' := by
  have hd2 := retreatApplied_dels s2 s2' e h2
  unfold retreatAppliedEvent at h2 ⊢
  cases hop : e.op with
  | insert i v =>
      rw [hop] at h2
      simp only [Option.bind_eq_bind] at h2 ⊢
      cases hq : retreatInsertion s2.items e.id with
      | none => rw [hq] at h2; cases h2
      | some L2' =>
          rw [hq] at h2
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h2
          rw [retreatInsertion_countOp] at hq
          obtain ⟨L1', hq1, hE⟩ := countOp_rel _ _ s1.items s2.items L2' h.1 e.id hq
          refine ⟨{ s1 with items := L1' }, ?_, ?_⟩
          · rw [retreatInsertion_countOp, hq1]; rfl
          · rw [← h2]; exact lrel_of_items P s1 s2 _ _ h hE rfl rfl
  | delete j =>
      rw [hop] at h2
      simp only at h2 ⊢
      unfold retreatRecordedDeletion at h2 ⊢
      rw [h.2 e.id he]
      cases ht : recordedDeletionTarget s2 e.id with
      | none => rw [ht] at h2; cases h2
      | some t =>
          rw [ht] at h2
          simp only [Option.bind_eq_bind, Option.bind_some] at h2 ⊢
          cases hq : retreatDeletion s2.items t with
          | none => rw [hq] at h2; cases h2
          | some L2' =>
              rw [hq] at h2
              simp only [Option.bind_some, Option.some.injEq] at h2
              rw [retreatDeletion_countOp] at hq
              obtain ⟨L1', hq1, hE⟩ := countOp_rel _ _ s1.items s2.items L2' h.1 t hq
              refine ⟨{ s1 with items := L1' }, ?_, ?_⟩
              · rw [retreatDeletion_countOp, hq1]; rfl
              · rw [← h2]; exact lrel_of_items P s1 s2 _ _ h hE rfl rfl

theorem advanceApplied_rel (P : List EventId) (s1 s2 s2' : MergeState) (e : Event) (h : LRel P s1 s2)
    (he : e.id ∉ P) (h2 : advanceAppliedEvent s2 e = some s2') :
    ∃ s1', advanceAppliedEvent s1 e = some s1' ∧ LRel P s1' s2' := by
  unfold advanceAppliedEvent at h2 ⊢
  cases hop : e.op with
  | insert i v =>
      rw [hop] at h2
      simp only [Option.bind_eq_bind] at h2 ⊢
      cases hq : advanceInsertion s2.items e.id with
      | none => rw [hq] at h2; cases h2
      | some L2' =>
          rw [hq] at h2
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h2
          rw [advanceInsertion_countOp] at hq
          obtain ⟨L1', hq1, hE⟩ := countOp_rel _ _ s1.items s2.items L2' h.1 e.id hq
          refine ⟨{ s1 with items := L1' }, ?_, ?_⟩
          · rw [advanceInsertion_countOp, hq1]; rfl
          · rw [← h2]; exact lrel_of_items P s1 s2 _ _ h hE rfl rfl
  | delete j =>
      rw [hop] at h2
      simp only at h2 ⊢
      unfold advanceRecordedDeletion at h2 ⊢
      rw [h.2 e.id he]
      cases ht : recordedDeletionTarget s2 e.id with
      | none => rw [ht] at h2; cases h2
      | some t =>
          rw [ht] at h2
          simp only [Option.bind_eq_bind, Option.bind_some] at h2 ⊢
          cases hq : advanceDeletion s2.items t with
          | none => rw [hq] at h2; cases h2
          | some L2' =>
              rw [hq] at h2
              simp only [Option.bind_some, Option.some.injEq] at h2
              rw [advanceDeletion_countOp] at hq
              obtain ⟨L1', hq1, hE⟩ := countOp_rel _ _ s1.items s2.items L2' h.1 t hq
              refine ⟨{ s1 with items := L1' }, ?_, ?_⟩
              · rw [advanceDeletion_countOp, hq1]; rfl
              · rw [← h2]; exact lrel_of_items P s1 s2 _ _ h hE rfl rfl

theorem fold_rel (P : List EventId) (step : MergeState → Event → Option MergeState)
    (hstep : ∀ s1 s2 s2' e, LRel P s1 s2 → e.id ∉ P → step s2 e = some s2' →
      ∃ s1', step s1 e = some s1' ∧ LRel P s1' s2') :
    ∀ (L : EventGraph) (s1 s2 s2' : MergeState), LRel P s1 s2 → (∀ e ∈ L, e.id ∉ P) →
      L.foldlM step s2 = some s2' → ∃ s1', L.foldlM step s1 = some s1' ∧ LRel P s1' s2' := by
  intro L
  induction L with
  | nil =>
      intro s1 s2 s2' h _ h2
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h2
      subst h2; exact ⟨s1, rfl, h⟩
  | cons e rest ih =>
      intro s1 s2 s2' h hP h2
      simp only [List.foldlM_cons] at h2 ⊢
      cases hq : step s2 e with
      | none => rw [hq] at h2; cases h2
      | some m2 =>
          rw [hq] at h2
          obtain ⟨m1, hm1, hrel⟩ := hstep s1 s2 m2 e h (hP e (List.mem_cons_self ..)) hq
          obtain ⟨s1', h1', hrel'⟩ := ih m1 m2 s2' hrel (fun x hx => hP x (List.mem_cons_of_mem _ hx)) h2
          exact ⟨s1', by rw [hm1]; exact h1', hrel'⟩

theorem changePrepareVersion_rel (P : List EventId) (s1 s2 s2' : MergeState) (applied : EventGraph)
    (old new : List EventId) (h : LRel P s1 s2)
    (hP : ∀ e ∈ eventsToRetreat applied old new ++ eventsToAdvance applied old new, e.id ∉ P)
    (h2 : changePrepareVersion s2 applied old new = some s2') :
    ∃ s1', changePrepareVersion s1 applied old new = some s1' ∧ LRel P s1' s2' := by
  unfold changePrepareVersion at h2 ⊢
  simp only [Option.bind_eq_bind] at h2 ⊢
  cases hr2 : (eventsToRetreat applied old new).foldlM (fun c ev => retreatAppliedEvent c ev) s2 with
  | none => rw [hr2] at h2; cases h2
  | some r2 =>
      rw [hr2] at h2
      simp only [Option.bind_some] at h2
      obtain ⟨r1, hr1, hrel⟩ := fold_rel P (fun c ev => retreatAppliedEvent c ev)
        (fun a b c ev => retreatApplied_rel P a b c ev) _ s1 s2 r2 h
        (fun x hx => hP x (List.mem_append_left _ hx)) hr2
      obtain ⟨a1, ha1, hrel'⟩ := fold_rel P (fun c ev => advanceAppliedEvent c ev)
        (fun a b c ev => advanceApplied_rel P a b c ev) _ r1 r2 s2' hrel
        (fun x hx => hP x (List.mem_append_right _ hx)) h2
      exact ⟨a1, by rw [hr1]; exact ha1, hrel'⟩

/-! ## The new deletion record -/

theorem applyNewDeletion_newLog (s s' : MergeState) (did : EventId) (j : Nat)
    (h : applyNewDeletion s did j = some s') :
    ∃ t, insertionAtPrepareIndex s.items j = some t ∧
      s'.deletions = { deletionId := did, targetId := t } :: s.deletions := by
  unfold applyNewDeletion resolveDeletion at h
  split at h
  · cases h
  · cases ht : insertionAtPrepareIndex s.items j with
    | none => simp [ht] at h
    | some t =>
        refine ⟨t, rfl, ?_⟩
        simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        cases hf : findMergeItem s.items t with
        | none => simp [hf] at h
        | some it =>
            simp only [hf, Option.bind_some] at h
            split at h
            · cases hq : replaceMergeItem s.items
                  { it with prepareCount := it.prepareCount + 1, effectVisible := false } with
              | none => simp [hq] at h
              | some L =>
                  simp only [hq, Option.bind_some, Option.some.injEq] at h
                  rw [← h]
            · cases h

theorem recordedDeletionTarget_cons (s : MergeState) (r : RecordedDeletion) (L : MergeItems) (id : EventId) :
    recordedDeletionTarget { items := L, deletions := r :: s.deletions } id =
      if r.deletionId == id then some r.targetId else recordedDeletionTarget s id := by
  unfold recordedDeletionTarget
  rw [List.find?_cons]
  cases r.deletionId == id <;> rfl

/-! ## Preparing with all old tombstones removed -/

section
variable {G : EventGraph} {pre : EventGraph} {T : List EventId} {D0 : List RecordedDeletion}

theorem prepare_dropAll (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hI : PostInv pre [] T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e) :
    prepareForEvent (dropState T b.merge) G b.applied b.prepareVersion e =
      some (dropState T (stepState G b e)) := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hprep := walk_prepare_exists G s (pre ++ mid) rest e b hvalid ht hs' hr
  have hsafe : ∀ x ∈ eventsToRetreat b.applied b.prepareVersion (parentVersionIds G e) ++
      eventsToAdvance b.applied b.prepareVersion (parentVersionIds G e), SafeFor T b.merge.deletions x := by
    intro x hx
    have hxp := not_pre_of_plan b e hI hfut x hx
    refine ⟨fun _ _ _ hT => hxp (hF.Tpre _ hT), ?_⟩
    intro t ht' hT
    cases hf : b.merge.deletions.find? (fun d => d.deletionId == x.id) with
    | none => rw [hf] at ht'; cases ht'
    | some r =>
        rw [hf] at ht'; simp only [Option.map_some, Option.some.injEq] at ht'
        have hr' := List.mem_of_find?_eq_some hf
        have hb := List.find?_some hf
        have hrid : r.deletionId = x.id := (eid_beq_iff _ _).mp hb
        exact hI.delT r hr' (by rw [hrid]; exact hxp) (ht' ▸ hT)
  have : prepareForEvent (dropState T b.merge) G b.applied b.prepareVersion e =
      (prepareForEvent b.merge G b.applied b.prepareVersion e).map (dropState T) := by
    unfold prepareForEvent
    simp only
    by_cases hc : ((parentVersionIds G e).all fun id => b.applied.any fun e => e.id == id) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact changePrepareVersion_dropState T b.merge b.applied _ _ hsafe
    · rw [ite_eq_right hc, ite_eq_right hc]; rfl
  rw [this, hprep]; rfl

/-- The cleared context relates to the basic one: same history and version,
    and its state is `dropState T` of the basic state up to `rightParent` and
    old deletions. -/
def GRel (T P : List EventId) (b c : ReplayContext) : Prop :=
  c.applied = b.applied ∧ c.prepareVersion = b.prepareVersion ∧ LRel P c.merge (dropState T b.merge)

/-- **Preparing both sides.** At a post-critical step, the basic context
    prepares (`stepState`), the related cleared context prepares to a state
    `Pc` that is again related to the basic prepared state minus `T`
    (retreat/advance never touch old records), and old tombstones are
    prepare-invisible. Shared by `gstep`, `fstep` and `fstep_rev`. -/
theorem cleared_prepare (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b c : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hI : PostInv pre [] T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (hrel : GRel T (pre.map Event.id) b c) :
    prepareForEvent b.merge G b.applied b.prepareVersion e = some (stepState G b e) ∧
      (∃ Pc, changePrepareVersion c.merge b.applied b.prepareVersion (parentVersionIds G e) = some Pc ∧
        prepareForEvent c.merge G c.applied c.prepareVersion e = some Pc ∧
        LRel (pre.map Event.id) Pc (dropState T (stepState G b e))) ∧
      (∀ x ∈ (stepState G b e).items, x.id ∈ T → visibleInPrepare x = false) := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hprep := walk_prepare_exists G s (pre ++ mid) rest e b hvalid ht hs' hr
  have hprepD := prepare_dropAll hvalid s ht hF mid rest e hs b hr hI hfut
  obtain ⟨hca, hcpv, hrelM⟩ := hrel
  have hplans : ∀ x ∈ eventsToRetreat b.applied b.prepareVersion (parentVersionIds G e) ++
      eventsToAdvance b.applied b.prepareVersion (parentVersionIds G e), x.id ∉ pre.map Event.id :=
    fun x hx => not_pre_of_plan b e hI hfut x hx
  have hchk : (parentVersionIds G e).all (fun id => b.applied.any (fun f => f.id == id)) = true := by
    unfold prepareForEvent at hprep
    simp only at hprep
    by_cases h : (parentVersionIds G e).all (fun id => b.applied.any (fun f => f.id == id)) = true
    · exact h
    · rw [ite_eq_right h] at hprep; cases hprep
  have hcpD : changePrepareVersion (dropState T b.merge) b.applied b.prepareVersion (parentVersionIds G e) =
      some (dropState T (stepState G b e)) := by
    unfold prepareForEvent at hprepD; simp only at hprepD; rw [ite_eq_left hchk] at hprepD; exact hprepD
  obtain ⟨Pc, hPc, hrelP⟩ := changePrepareVersion_rel (pre.map Event.id) c.merge (dropState T b.merge) _
    b.applied b.prepareVersion (parentVersionIds G e) hrelM hplans hcpD
  refine ⟨hprep, ⟨Pc, hPc, ?_, hrelP⟩, ?_⟩
  · unfold prepareForEvent; simp only; rw [hca, hcpv, ite_eq_left hchk]; exact hPc
  · intro x hx hxT
    have := tomb_count hF b hI e hfut x hx hxT
    unfold visibleInPrepare
    cases hq : (x.prepareCount == 1)
    · rfl
    · rw [beq_iff_eq] at hq; omega

theorem gstep (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b b' c : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b') (hI : PostInv pre [] T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id)
    (hins : (∃ p v, e.op = .insert p v) →
      ∀ f ∈ pre ++ mid, (∃ p v, f.op = .insert p v) → f.id ∈ parentVersionIds G e)
    (hrel : GRel T (pre.map Event.id) b c) :
    ∃ c', replayOneEvent G c e = some c' ∧ GRel T (pre.map Event.id) b' c' := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  obtain ⟨hprep, ⟨Pc, -, hpc, hrelP⟩, hTvis⟩ := cleared_prepare hvalid s ht hF mid rest e hs b c hr hI hfut hrel
  obtain ⟨hca, -, -⟩ := hrel
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G s hvalid ht (pre ++ mid) [] (e :: rest)
    emptyReplayContext b (by rw [List.nil_append]; exact hs') rfl (walkInvariant_empty G)
    effectInv_empty hr
  simp only [List.nil_append] at happ
  obtain ⟨p, m, hp, hm, hout⟩ := (replayOneEvent_iff_witness G b b' e).mp hstep
  rw [hprep] at hp; cases hp
  have hTnot : e.id ∉ T := fun h => he (hF.Tpre _ h)
  subst hout
  cases hop : e.op with
  | insert pos ch =>
      have hm' : applyNewInsertion (stepState G b e) e.id pos ch = some m := by
        simpa [applyNewEvent, hop] using hm
      have hcount : ∀ x ∈ (stepState G b e).items, x.prepareCount ≠ 0 := by
        intro x hx
        obtain ⟨x', hx', _, _, _, hc⟩ := mem_normalize _ _ _ x hx
        rw [hc]
        unfold expectedCountOf
        obtain ⟨f, hf, hfid, i0, v0, hfop⟩ := hinv.pctx.prov x' hx'
        rw [happ] at hf
        have := hins ⟨pos, ch, hop⟩ f hf ⟨i0, v0, hfop⟩
        rw [hfid] at this
        rw [contains_of_mem this]
        simp
      obtain ⟨mD, hmD, hEmD⟩ := applyNewInsertion_dropAll T _ m e.id pos ch hcount hTvis hTnot hm'
      have hcountD : ∀ x ∈ (dropState T (stepState G b e)).items, x.prepareCount ≠ 0 :=
        fun x hx => hcount x (List.mem_filter.mp hx).1
      have hcountC := counts_of_erase _ _ hrelP.1.symm hcountD
      have hcg := applyNewInsertion_congr Pc (dropState T (stepState G b e)) hrelP.1 hcountC e.id pos ch
      rw [hmD] at hcg
      cases hmc : applyNewInsertion Pc e.id pos ch with
      | none => rw [hmc] at hcg; cases hcg
      | some mc =>
          rw [hmc] at hcg
          simp only [Option.map_some, Option.some.injEq] at hcg
          refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
            (replayOneEvent_iff_witness G c _ e).mpr ⟨Pc, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
            by simp [hca], rfl, ?_⟩
          obtain ⟨_, _, _, hdc⟩ := applyNewInsertion_record _ _ _ _ _ hmc
          obtain ⟨_, _, _, hdm⟩ := applyNewInsertion_record _ _ _ _ _ hm'
          refine lrel_of_items _ Pc (dropState T (stepState G b e)) _ _ hrelP ?_ hdc ?_
          · rw [hcg, hEmD]; exact (eraseRPs_dropIds _ _).symm ▸ rfl
          · exact hdm
  | delete j =>
      have hm' : applyNewDeletion (stepState G b e) e.id j = some m := by
        simpa [applyNewEvent, hop] using hm
      have hmD := applyNewDeletion_dropState T (stepState G b e) e.id j hTvis
      rw [hm'] at hmD
      have hcg := applyNewDeletion_congr Pc (dropState T (stepState G b e)) hrelP.1 e.id
        (by rw [hrelP.2 e.id he]) j
      rw [hmD] at hcg
      cases hmc : applyNewDeletion Pc e.id j with
      | none => rw [hmc] at hcg; cases hcg
      | some mc =>
          rw [hmc] at hcg
          simp only [Option.map_some, Option.some.injEq] at hcg
          refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
            (replayOneEvent_iff_witness G c _ e).mpr ⟨Pc, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
            by simp [hca], rfl, hcg, ?_⟩
          obtain ⟨t1, ht1, hd1⟩ := applyNewDeletion_newLog _ _ e.id j hmc
          obtain ⟨t2, ht2, hd2⟩ := applyNewDeletion_newLog _ _ e.id j hmD
          have ht12 : t1 = t2 := by
            rw [← insertionAtPrepareIndex_erase, hrelP.1, insertionAtPrepareIndex_erase] at ht1
            rw [ht1] at ht2; exact Option.some.inj ht2
          intro id hid
          have e1 : recordedDeletionTarget mc id =
              if e.id == id then some t1 else recordedDeletionTarget Pc id := by
            unfold recordedDeletionTarget; rw [hd1, List.find?_cons]; cases (e.id == id) <;> rfl
          have e2 : recordedDeletionTarget (dropState T m) id =
              if e.id == id then some t2 else recordedDeletionTarget (dropState T (stepState G b e)) id := by
            unfold recordedDeletionTarget
            have hd2' : m.deletions = { deletionId := e.id, targetId := t2 } ::
                (dropState T (stepState G b e)).deletions := hd2
            show ((m.deletions).find? _).map _ = _
            rw [hd2', List.find?_cons]; cases (e.id == id) <;> rfl
          rw [e1, e2, ht12, hrelP.2 id hid]

end

/-! ## The relation at the clearing point -/

/-- **Clearing starts the relation.** After `k` scheduled events, the cleared
    context is related to the basic one: same history and version, the
    records are the basic ones minus the tombstones, and no deletion of a
    later event is logged on either side. -/
theorem grel_setup (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat) (c0 : ReplayContext)
    (hc0 : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c0) :
    GRel (oldTombs c0) ((sch.take k).map Event.id) c0 (clearCtx c0) := by
  have ht := topoOrder_of_schedule G sch hsch
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G sch hvalid ht (sch.take k) [] (sch.drop k)
    emptyReplayContext c0 (by rw [List.nil_append, List.take_append_drop]) rfl
    (walkInvariant_empty G) effectInv_empty hc0
  simp only [List.nil_append] at happ
  have hnd : (c0.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (sch.take k) emptyReplayContext c0 empty_unique_merge_ids hc0
  -- no logged deletion belongs to a later event
  have hnoPost : ∀ (D : List RecordedDeletion), (∀ r ∈ D, r ∈ c0.merge.deletions) →
      ∀ id, id ∉ (sch.take k).map Event.id → D.find? (fun d => d.deletionId == id) = none := by
    intro D hD id hid
    cases hf : D.find? (fun d => d.deletionId == id) with
    | none => rfl
    | some r =>
        exfalso
        have hr := hD r (List.mem_of_find?_eq_some hf)
        have hb := List.find?_some hf
        have hrid : r.deletionId = id := (eid_beq_iff _ _).mp hb
        obtain ⟨d, hd, hdid, _⟩ := hinv.pctx.dels r hr
        rw [happ] at hd
        exact hid (hrid ▸ hdid ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show eraseRPs (c0.merge.items.filter (·.effectVisible)) = eraseRPs (dropIds (oldTombs c0) c0.merge.items)
    rw [filter_visible_eq_dropIds _ hnd]; rfl
  · intro id hid
    unfold recordedDeletionTarget
    rw [hnoPost (clearCtx c0).merge.deletions (fun r hr => (List.mem_filter.mp hr).1) id hid,
      hnoPost (dropState (oldTombs c0) c0.merge).deletions (fun r hr => hr) id hid]

/-! ## The whole continuation -/

section
variable {G sch : EventGraph} {k : Nat} {T : List EventId} {D0 : List RecordedDeletion}

/-- `gstep` for a post-critical basic context. -/
theorem PostCritical.gstep {i : Nat} {b b' c : ReplayContext} {e : Event}
    (hP : PostCritical G sch k [] T D0 i b) (he : sch[i]? = some e)
    (hins : (∃ p v, e.op = .insert p v) →
      ∀ f ∈ sch.take i, (∃ p v, f.op = .insert p v) → f.id ∈ parentVersionIds G e)
    (hrel : GRel T ((sch.take k).map Event.id) b c) (hstep : replayOneEvent G b e = some b') :
    ∃ c', replayOneEvent G c e = some c' ∧
      (PostCritical G sch k [] T D0 (i + 1) b' ∧ GRel T ((sch.take k).map Event.id) b' c') := by
  obtain ⟨hs, hmid, hr, hfe, hfr⟩ := hP.view he
  obtain ⟨c', hc', hrel'⟩ := EgWalker.gstep hP.valid sch hP.topo hP.facts _ _ e hs b b' c hr hstep
    hP.inv hfe hfr (fun hop f hf hfop => hins hop f (by rw [← hmid]; exact hf) hfop) hrel
  exact ⟨c', hc', hP.step he hstep, hrel'⟩

end

/-! ## Main theorem -/

/-- **Full tombstone clearing preserves the document when the post-critical
    insertions are causally ordered.** Hypotheses:
    * `hbase`, `hfut`: the version after the first `k` scheduled events is
      critical;
    * `hins`: every later insertion has every earlier scheduled insertion in
      its causal past. Deletions may be concurrent with anything.

    Then, whenever the basic replay succeeds, the tombstone-clearing replay
    `replayClearedAt G k` succeeds with the same visible tagged document. -/
theorem cleared_document_eq_insertOrdered (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f)
    (hins : ∀ i, k ≤ i → ∀ e, sch[i]? = some e → (∃ p v, e.op = .insert p v) →
      ∀ f ∈ sch.take i, (∃ p v, f.op = .insert p v) → f.id ∈ parentVersionIds G e)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    ∃ s', replayClearedAt G k = some s' ∧ effectTaggedDocument s'.items = effectTaggedDocument s.items := by
  rw [replayClearedAt_eq hsch]
  apply two_phase_forward hsch k clearCtx (fun s => effectTaggedDocument s.items) _ s hs
  intro c0 bF hc0 hbF
  have hP0 := postCritical_setup_nil hvalid hsch k c0 hc0 (hbase c0 hc0) (fut_of_drop hfut)
  obtain ⟨cF, hcF, hPF, hrelF⟩ := forward sch (fun _ => replayOneEvent G) (fun _ => replayOneEvent G)
    (fun i b c => PostCritical G sch k [] (oldTombs c0) c0.merge.deletions i b ∧
      GRel (oldTombs c0) ((sch.take k).map Event.id) b c)
    (fun i _ _ _ _ he h hstep => h.1.gstep he (hins i h.1.le _ he) h.2 hstep)
    (sch.drop k) k c0 (clearCtx c0) rfl ⟨hP0, grel_setup G hvalid sch hsch k c0 hc0⟩ bF
    (by rw [ifold_const]; exact hbF)
  rw [ifold_const] at hcF
  exact ⟨cF, hcF, (effect_of_cleared (oldTombs c0) _ _ hrelF.2.2.1 hPF.invisible).symm⟩

/-! ## Executable hypotheses and a concurrent example -/

def isInsertB (e : Event) : Bool :=
  match e.op with
  | .insert _ _ => true
  | .delete _ => false

theorem isInsertB_iff (e : Event) : isInsertB e = true ↔ ∃ p v, e.op = .insert p v := by
  unfold isInsertB
  cases e.op with
  | insert p v => simp
  | delete j => simp

/-- From scheduled index `j` on, every insertion has every earlier scheduled
    insertion in its causal past. -/
def insertOrderedFrom (G sch : EventGraph) (j : Nat) : Bool :=
  (List.range sch.length).all (fun i => decide (i < j) ||
    match sch[i]? with
    | some e => !isInsertB e ||
        (sch.take i).all (fun f => !isInsertB f || (parentVersionIds G e).contains f.id)
    | none => true)

theorem insertOrderedFrom_spec (G sch : EventGraph) (j : Nat) (h : insertOrderedFrom G sch j = true) :
    ∀ i, j ≤ i → ∀ e, sch[i]? = some e → (∃ p v, e.op = .insert p v) →
      ∀ f ∈ sch.take i, (∃ p v, f.op = .insert p v) → f.id ∈ parentVersionIds G e := by
  intro i hji e he hei f hf hfi
  have hlt : i < sch.length := by
    rcases Nat.lt_or_ge i sch.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at he; cases he
  unfold insertOrderedFrom at h
  have hi := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  have hnot : decide (i < j) = false := by simp; omega
  rw [hnot, Bool.false_or, he] at hi
  simp only at hi
  rw [(isInsertB_iff e).mpr hei, Bool.not_true, Bool.false_or] at hi
  have := List.all_eq_true.mp hi f hf
  rw [(isInsertB_iff f).mpr hfi, Bool.not_true, Bool.false_or] at this
  exact mem_of_contains this

/-- **Corollary with executable hypotheses.** If the version after scheduled
    event `k` is critical (`criticalAfter`) and insertions are causally
    ordered from index `k + 1` on (`insertOrderedFrom`), clearing all
    tombstones after `k + 1` events preserves the document of every
    successful basic replay. -/
theorem cleared_document_eq_of_insertOrderedFrom (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat) (e : Event)
    (he : sch[k]? = some e) (hcrit : criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true)
    (hord : insertOrderedFrom G sch (k + 1) = true) (s : MergeState)
    (hs : replayEgWalkerState G = some s) :
    (replayClearedAt G (k + 1)).map (fun s' => effectTaggedDocument s'.items) =
      some (effectTaggedDocument s.items) := by
  obtain ⟨hbase, hfut⟩ := critical_hyps G sch k e he hcrit
  obtain ⟨s', hs', hdoc⟩ := cleared_document_eq_insertOrdered G hvalid sch hsch (k + 1) hbase hfut
    (insertOrderedFrom_spec G sch (k + 1) hord) s hs
  rw [hs']; simp [hdoc]

/-- A concurrent continuation: after the critical version (event 3), replica 1
    inserts `x` while replica 2 concurrently deletes `a`. -/
def concExample : EventGraph :=
  [ { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' },
    { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 1 'b' },
    { id := ⟨1, 2⟩, parents := [⟨1, 1⟩], op := .delete 1 },
    { id := ⟨2, 0⟩, parents := [⟨1, 2⟩], op := .delete 0 },
    { id := ⟨1, 3⟩, parents := [⟨1, 2⟩], op := .insert 1 'x' } ]

/-- The hypotheses of `cleared_document_eq_of_insertOrderedFrom` hold at
    `k = 2`, while the sequential hypothesis fails (the continuation is
    concurrent). -/
theorem concExample_hypotheses :
    (topologicalEvents concExample).map (fun sch =>
      (match sch[2]? with
        | some e => criticalAfter concExample (sch.take 2) e (sch.drop 3)
        | none => false) &&
      insertOrderedFrom concExample sch 3 && !sequentialFrom concExample sch 2) = some true := by
  decide

/-- In `concExample` the cleared state differs from the basic one (in
    `rightParent`), but the documents agree. -/
theorem concExample_states_differ :
    (replayClearedAt concExample 3).map (fun s => s.items.map MergeItem.rightParent) ≠
      (replayEgWalkerState concExample).map (fun s => s.items.map MergeItem.rightParent) := by
  decide

/-! ## Why `hbase` is needed: a kernel-checked failure -/

/-- Replica 3 inserts `j`; replica 1 deletes it and then inserts `c`; replica
    2 concurrently inserts `p` and finally merges. -/
def clearFailExample : EventGraph :=
  [ { id := ⟨3, 0⟩, parents := [], op := .insert 0 'j' },
    { id := ⟨1, 0⟩, parents := [⟨3, 0⟩], op := .delete 0 },
    { id := ⟨2, 0⟩, parents := [⟨3, 0⟩], op := .insert 0 'p' },
    { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 0 'c' },
    { id := ⟨2, 1⟩, parents := [⟨1, 1⟩, ⟨2, 0⟩], op := .insert 1 'o' } ]

/-- After 4 events every later event has all of them in its causal past
    (`hfut` holds), but the prepare version after the 4th scheduled event does
    not contain them all (`hbase` fails). -/
theorem clearFail_hfut_not_hbase :
    (topologicalEvents clearFailExample).map (fun sch =>
      (sch.drop 4).all (fun f => (sch.take 4).all (fun x =>
        (parentVersionIds clearFailExample f).contains x.id)) &&
      (match (sch.take 4).foldlM (replayOneEvent clearFailExample) emptyReplayContext with
        | some c => !(sch.take 4).all (fun x => c.prepareVersion.contains x.id)
        | none => false)) = some true := by
  decide

/-- The basic replay succeeds, but full clearing after 4 events fails: a
    deletion that must later be advanced targets a cleared tombstone. -/
theorem clearFail_basic_succeeds : (replayEgWalkerState clearFailExample).isSome = true := by decide
theorem clearFail_cleared_fails : replayClearedAt clearFailExample 4 = none := by decide

end EgWalker
