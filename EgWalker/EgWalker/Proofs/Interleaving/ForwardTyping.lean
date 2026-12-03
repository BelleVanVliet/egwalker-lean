import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Interleaving.NonInterleaving

/-!
# Forward typing produces right-child chains

This module links event-level typing to the tree chains used by
`concurrent_passages_nonInterleaved`.

**Forward step.** `b.parents = [a.id]`, `a` inserts at index `i`, and `b`
inserts at `i + 1`, directly after `a`'s character. Then the record created
by `b` has `originLeft = a` and `rightParent = none` (`forward_step_record`).
So `b` is a right child of `a` in the Fugue tree. The metadata persists to the
final state (`keys_persist`), so `treePar b = a` there.

Ingredients:
* `prepare_reconstruction`: `b`'s prepare document is the replay of `b`'s
  causal past.
* `same_doc_of_same_ids`: that equals the replay of `a`'s local history,
  because closed sub-histories with the same events replay to the same
  document (restriction law and `EffectInv`).
* `executable_correct_insertion_position`: in that document `a` is at index
  `i`. So `b`'s gap lies right after `a`'s record.
* The causal rank (`origins_earlier`): no present record after the gap can have
  `originLeft = a`, so the conditional right parent is `none`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Replays of closed sub-histories with the same events -/

theorem replay_effectInv (Y : EventGraph) (hY : StructurallyValid Y) (s : MergeState)
    (hs : replayEgWalkerState Y = some s) : EffectInv s := by
  unfold replayEgWalkerState at hs
  cases hsch : topologicalEvents Y with
  | none => simp [hsch] at hs
  | some sch =>
      cases hf : sch.foldlM (fun ctx event => replayOneEvent Y ctx event) emptyReplayContext with
      | none => simp [hsch, hf] at hs
      | some c =>
          simp [hsch, hf] at hs
          subst hs
          exact (walk_prefix_invariants Y sch hY (topoOrder_of_schedule Y sch hsch) sch [] []
            emptyReplayContext c (by simp) rfl (walkInvariant_empty Y) effectInv_empty hf).2.1

theorem effect_doc_of_pv (D₁ D₂ : List RecordedDeletion) (hD : ∀ r, r ∈ D₁ ↔ r ∈ D₂) :
    ∀ (l₁ l₂ : MergeItems), l₁.map itemPV = l₂.map itemPV →
      (∀ x ∈ l₁, (x.effectVisible = true ↔ ∀ r ∈ D₁, r.targetId ≠ x.id)) →
      (∀ x ∈ l₂, (x.effectVisible = true ↔ ∀ r ∈ D₂, r.targetId ≠ x.id)) →
      effectTaggedDocument l₁ = effectTaggedDocument l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h _ _; cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x r ih =>
      intro l₂ h h₁ h₂
      cases l₂ with
      | nil => simp at h
      | cons y r' =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hid : x.id = y.id := congrArg Prod.fst h.1
          have hv : x.value = y.value := congrArg Prod.snd h.1
          have hrest := ih r' h.2 (fun z hz => h₁ z (List.mem_cons_of_mem _ hz))
            (fun z hz => h₂ z (List.mem_cons_of_mem _ hz))
          have he : x.effectVisible = y.effectVisible := by
            apply Bool.eq_iff_iff.mpr
            rw [h₁ x (List.mem_cons_self ..), h₂ y (List.mem_cons_self ..), hid]
            constructor
            · intro hh rr hr; exact hh rr ((hD rr).mpr hr)
            · intro hh rr hr; exact hh rr ((hD rr).mp hr)
          unfold effectTaggedDocument at hrest ⊢
          simp only [List.filter_cons, visibleInEffect, he]
          by_cases hy : y.effectVisible = true
          · simp [hy, hrest, hid, hv]
          · simp [hy, hrest]

/-- Closed sub-histories with the same events replay to the same document. -/
theorem same_doc_of_same_ids (X Y₁ Y₂ : EventGraph) (hX : StructurallyValid X) (sX : MergeState)
    (hrun : replayEgWalkerState X = some sX)
    (h₁ : ClosedSubHistory X Y₁) (h₂ : ClosedSubHistory X Y₂)
    (hids : ∀ x : EventId, x ∈ Y₁.map Event.id ↔ x ∈ Y₂.map Event.id) :
    ∃ s₁ s₂, replayEgWalkerState Y₁ = some s₁ ∧ replayEgWalkerState Y₂ = some s₂ ∧
      effectTaggedDocument s₁.items = effectTaggedDocument s₂.items := by
  obtain ⟨s₁, hs₁, hr₁, hd₁⟩ := restrictionLaw_holds X Y₁ sX hX h₁ hrun
  obtain ⟨s₂, hs₂, hr₂, hd₂⟩ := restrictionLaw_holds X Y₂ sX hX h₂ hrun
  have hc : ∀ z, (Y₁.map Event.id).contains z = (Y₂.map Event.id).contains z := by
    intro z; apply Bool.eq_iff_iff.mpr; rw [contains_eq_true_iff, contains_eq_true_iff]; exact hids z
  refine ⟨s₁, s₂, hs₁, hs₂, ?_⟩
  have hpv : s₁.items.map itemPV = s₂.items.map itemPV := by
    rw [hr₁, hr₂]; congr 1; apply List.filter_congr; intro x _; exact hc x.id
  have hD : ∀ r, r ∈ s₁.deletions ↔ r ∈ s₂.deletions := by
    intro r; rw [hd₁, hd₂, hc]
  exact effect_doc_of_pv _ _ hD _ _ hpv
    (replay_effectInv Y₁ (closedSub_structurallyValid X Y₁ hX h₁) s₁ hs₁)
    (replay_effectInv Y₂ (closedSub_structurallyValid X Y₂ hX h₂) s₂ hs₂)

/-! ## The causal past of a single event -/

/-- `closure [a] = {a} ∪ closure a.parents`. -/
theorem closure_single (G : EventGraph) (hvalid : StructurallyValid G) (a : Event) (ha : a ∈ G)
    (x : EventId) :
    x ∈ causalClosureIds G [a.id] ↔ x = a.id ∨ x ∈ causalClosureIds G a.parents := by
  rw [← inVersion_iff_mem_closure G hvalid.2.1, ← inVersion_iff_mem_closure G hvalid.2.1]
  unfold InVersion
  constructor
  · rintro (hx | ⟨tip, htip, hb⟩)
    · left; simpa using hx
    · simp at htip; subst htip
      right; exact hb_last G hvalid.1 a ha x _ hb rfl
  · rintro (hx | hx)
    · left; simp [hx]
    · right
      refine ⟨a.id, by simp, ?_⟩
      rcases hx with hx | ⟨tip, htip, hb⟩
      · exact HappensBefore.direct ⟨a, ha, rfl, hx⟩
      · exact HappensBefore.trans hb (HappensBefore.direct ⟨a, ha, rfl, htip⟩)

/-! ## Helper facts -/

/-- Causal predecessors come earlier in a topological order. -/
theorem posIn_lt_of_pv (G sch : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G sch)
    (a : Event) (ha : a ∈ sch) (x : EventId) (hx : x ∈ parentVersionIds G a) :
    posIn (sch.map Event.id) x < posIn (sch.map Event.id) a.id := by
  obtain ⟨a1, a2, hsplit⟩ := List.append_of_mem ha
  have havail := topo_parentVersion_available G sch a1 a2 a hvalid ht hsplit
  have hxa : x ∈ a1.map Event.id := by
    obtain ⟨y, hy, hyid⟩ := List.any_eq_true.mp (List.all_eq_true.mp havail x hx)
    exact List.mem_map.mpr ⟨y, hy, (eid_beq_iff _ _).mp hyid⟩
  have hnd := ht.nodup
  rw [hsplit] at hnd ⊢
  simp only [List.map_append, List.map_cons] at hnd ⊢
  have hnotin : a.id ∉ a1.map Event.id := by
    intro hm; exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_cons_self ..) rfl
  rw [posIn_not_mem _ _ _ hnotin, posIn_self]
  have := posIn_mem (a1.map Event.id) (a.id :: a2.map Event.id) x hxa
  omega

/-- The prepare-visible record just before a nonzero gap for index `idx + 1` is the
    `idx`-th entry of the prepare document. -/
theorem gap_entry (items : MergeItems) (idx gap : Nat)
    (h : prepareGapIndex items (idx + 1) = some gap) :
    gap ≠ 0 ∧ ∃ y, items[gap - 1]? = some y ∧
      (prepareTaggedDocument items)[idx]? = some (y.id, y.value) := by
  obtain ⟨hle, hcount⟩ := prepareGapIndex_spec items (idx + 1) gap h
  have hg0 : gap ≠ 0 := by
    intro h0; subst h0; simp at hcount
  obtain ⟨y, hy, hvis⟩ := gap_left_visible items (idx + 1) gap h hg0
  refine ⟨hg0, y, hy, ?_⟩
  have htake : items.take gap = items.take (gap - 1) ++ [y] := by
    have hlt : gap - 1 < items.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hy
    have := List.take_add_one (l := items) (i := gap - 1)
    rw [show gap - 1 + 1 = gap by omega, List.getElem?_eq_getElem hlt] at this
    rw [this]; simp at hy; rw [hy]; rfl
  have hfilt : (items.take gap).filter visibleInPrepare =
      (items.take (gap - 1)).filter visibleInPrepare ++ [y] := by
    rw [htake, List.filter_append]; simp [hvis]
  have hlen : ((items.take (gap - 1)).filter visibleInPrepare).length = idx := by
    have := congrArg List.length hfilt; rw [hcount] at this; simp at this; omega
  unfold prepareTaggedDocument
  have hall : items.filter visibleInPrepare =
      (items.take (gap - 1)).filter visibleInPrepare ++ [y] ++ (items.drop gap).filter visibleInPrepare := by
    rw [← hfilt, ← List.filter_append, List.take_append_drop]
  rw [hall, List.getElem?_map]
  rw [List.getElem?_append_left (by simp [hlen]), List.getElem?_append_right (by simp [hlen])]
  simp [hlen]

/-! ## The forward step -/

/-- **Forward typing step.** If `b`'s only parent is `a`, and `b` inserts
    directly after `a`'s character, then `b`'s record is a right child of `a`:
    `originLeft = a` and `rightParent = none`. -/
theorem forward_step_record (G : EventGraph) (hvalid : StructurallyValid G) (sG : MergeState)
    (hG : replayEgWalkerState G = some sG) (sch : EventGraph) (hsch : topologicalEvents G = some sch)
    (pre post : EventGraph) (a b : Event) (hs : sch = pre ++ b :: post) (ctx ctx' : ReplayContext)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (hstep : replayOneEvent G ctx b = some ctx') (ha : a ∈ G) (hpar : b.parents = [a.id])
    (i : Nat) (va vb : Char) (hopa : a.op = .insert i va) (hopb : b.op = .insert (i + 1) vb) :
    ∃ x ∈ ctx'.merge.items, x.id = b.id ∧ x.originLeft = some a.id ∧ x.rightParent = none := by
  have ht := topoOrder_of_schedule G sch hsch
  have hm := walk_step_forward G sch pre post b ctx ctx' hvalid ht hs hr hstep
  have hm' : applyNewInsertion (stepState G ctx b) b.id (i + 1) vb = some ctx'.merge := by
    simpa [applyNewEvent, hopb] using hm
  obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
  have hprep := walk_prepare_exists G sch pre post b ctx hvalid ht hs hr
  obtain ⟨sY, hsY, hdocY⟩ := prepare_reconstruction G (restrictsBelow_of_valid G hvalid) sch pre post
    b ctx (stepState G ctx b) hvalid hsch hs hr hprep
  rw [hpar] at hsY
  -- the causal past of `b` and the local history of `a` have the same events
  have h1 : ClosedSubHistory G (causalPast G [a.id]) := causalPast_closedSub G hvalid [a.id]
  have hHvalid := localHistory_structurallyValid G hvalid a ha
  have h2 : ClosedSubHistory G (localHistory G a) := by
    rw [localHistory_eq G hvalid.2.1]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with h | h
      · rw [h]; exact ha
      · exact ((mem_causalPast G _ y).mp h).1
    · exact hHvalid.1
    · exact hHvalid.2.1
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
  obtain ⟨s1, s2, hs1, hs2, hdoc12⟩ := same_doc_of_same_ids G _ _ hvalid sG hG h1 h2 hids
  rw [hsY] at hs1; cases hs1
  have hcip := executable_correct_insertion_position G hvalid a ha (effectTaggedDocument s2.items)
    (by unfold replayEgWalkerTagged; rw [hs2]; rfl) i va hopa
  have hpd : (prepareTaggedDocument (stepState G ctx b).items)[i]? = some (a.id, va) := by
    rw [← hdocY, hdoc12]; exact hcip
  obtain ⟨hg0, y, hy, hyd⟩ := gap_entry _ i gap hgap
  rw [hpd] at hyd
  have hya : y.id = a.id := by simp at hyd; exact hyd.1.symm
  -- the new record and its membership
  have hgle := (prepareGapIndex_spec _ _ _ hgap).1
  have hd := scanInsertionGap_le _ (newRecord (stepState G ctx b).items b.id vb gap) gap hgle
  refine ⟨newRecord (stepState G ctx b).items b.id vb gap, ?_, rfl, ?_, ?_⟩
  · rw [hitems, insertIdx_take_drop _ _ _ hd]; simp
  · simp [newRecord, insertOrigins, hg0, hy, hya]
  · -- no present record after the gap has `originLeft = a`
    have hOL : (insertOrigins (stepState G ctx b).items gap).1 = some a.id := by
      simp [insertOrigins, hg0, hy, hya]
    show (insertOrigins (stepState G ctx b).items gap).2 = none
    cases hrp : (insertOrigins (stepState G ctx b).items gap).2 with
    | none => rfl
    | some r =>
        exfalso
        have hrp' : insertionRightParent (stepState G ctx b).items gap (some a.id) = some r := by
          rw [← hOL]; exact hrp
        obtain ⟨z, as, bs, hdrop, _, hzc, _, hzol⟩ := rightParent_found _ _ _ r hrp'
        have hzP : z ∈ (stepState G ctx b).items :=
          List.mem_of_mem_drop (by rw [hdrop]; simp)
        obtain ⟨z', hz', hzid, hzol', _, hzcnt⟩ := mem_normalize _ _ _ z hzP
        -- `z` is in `b`'s parent version
        have hzV : z'.id ∈ parentVersionIds G b := by
          rw [hzcnt] at hzc
          unfold expectedCountOf at hzc
          cases hc : (parentVersionIds G b).contains z'.id
          · rw [hc] at hzc; simp at hzc
          · exact mem_of_contains hc
        have hzV' : z'.id ∈ causalClosureIds G [a.id] := by
          have : parentVersionIds G b = causalClosureIds G b.parents := rfl
          rw [this, hpar] at hzV; exact hzV
        rcases (closure_single G hvalid a ha z'.id).mp hzV' with hza | hzpa
        · -- `z` would be `a` itself, but it lies after `a`'s record
          have hnd : ((stepState G ctx b).items.map MergeItem.id).Nodup := by
            have hu := unique_merge_ids_fold G pre emptyReplayContext ctx empty_unique_merge_ids hr
            unfold stepState normalizeItems; rw [List.map_map]; exact hu
          have hsplit : (stepState G ctx b).items =
              (stepState G ctx b).items.take gap ++ (as ++ z :: bs) := by
            rw [← hdrop, List.take_append_drop]
          have hyin : y ∈ (stepState G ctx b).items.take gap := by
            have hlt : gap - 1 < (stepState G ctx b).items.length := by omega
            rw [List.getElem?_eq_getElem hlt] at hy
            simp at hy; rw [← hy]
            exact List.mem_iff_getElem.mpr ⟨gap - 1, by simp; omega, by simp⟩
          rw [hsplit, List.map_append] at hnd
          exact (List.nodup_append.mp hnd).2.2 y.id (List.mem_map.mpr ⟨y, hyin, rfl⟩) z.id
            (List.mem_map.mpr ⟨z, by simp, rfl⟩) (by rw [hya, hzid, hza])
        · -- `z` is a causal predecessor of `a`, but has `a` as an origin
          have hzlt := origins_earlier G sch pre post b ctx hvalid ht hs hr z' hz' a.id
            (Or.inl (by rw [← hzol', hzol]))
          have haS : a ∈ sch := (mem_schedule_iff G sch hvalid hsch a).mpr ha
          have := posIn_lt_of_pv G sch hvalid ht a haS z'.id hzpa
          omega

/-! ## Persistence of record metadata -/

/-- One replay step keeps every record key (ID, `originLeft`, `rightParent`). -/
theorem keys_mono_step (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (pre' post' : EventGraph) (e : Event) (c c' : ReplayContext) (hs : s = pre' ++ e :: post')
    (hr : pre'.foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hstep : replayOneEvent G c e = some c') :
    ∀ k ∈ keysOf c.merge.items, k ∈ keysOf c'.merge.items := by
  have hm := walk_step_forward G s pre' post' e c c' hvalid ht hs hr hstep
  intro k hk
  rw [← keysOf_stepState G c e] at hk
  cases hop : e.op with
  | delete j =>
      have hm' : applyNewDeletion (stepState G c e) e.id j = some c'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape _ _ e.id j hm'
      have hu : UniqueMergeIds c.merge.items :=
        unique_merge_ids_fold G pre' emptyReplayContext c empty_unique_merge_ids hr
      have huS : UniqueMergeIds (stepState G c e).items := by
        unfold UniqueMergeIds stepState normalizeItems; rw [List.map_map]; exact hu
      have : keysOf c'.merge.items = keysOf (stepState G c e).items := by
        unfold keysOf
        rw [hitems, core_del_replace _ huS it hit, List.map_map]
        apply List.map_congr_left
        intro x _
        simp only [Function.comp, treeKey, coreOL, coreRP, coreSetEff]
        split <;> rfl
      rw [this]; exact hk
  | insert i v =>
      have hm' : applyNewInsertion (stepState G c e) e.id i v = some c'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
      have hgle := (prepareGapIndex_spec _ _ _ hgap).1
      have hd := scanInsertionGap_le _ (newRecord (stepState G c e).items e.id v gap) gap hgle
      obtain ⟨x, hx, rfl⟩ := (mem_keysOf _ _).mp hk
      apply (mem_keysOf _ _).mpr
      refine ⟨x, ?_, rfl⟩
      rw [hitems, insertIdx_take_drop _ _ _ hd]
      rw [← List.take_append_drop (scanInsertionGap (stepState G c e).items
        (newRecord (stepState G c e).items e.id v gap) gap) (stepState G c e).items] at hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- Keys persist along the rest of a topological order. -/
theorem keys_persist (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s) :
    ∀ (post pre : EventGraph) (c c' : ReplayContext), s = pre ++ post →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some c →
      post.foldlM (replayOneEvent G) c = some c' →
      ∀ k ∈ keysOf c.merge.items, k ∈ keysOf c'.merge.items := by
  intro post
  induction post with
  | nil =>
      intro pre c c' _ _ h k hk
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact hk
  | cons e post ih =>
      intro pre c c' hs hr h k hk
      simp only [List.foldlM_cons] at h
      cases hstep : replayOneEvent G c e with
      | none => rw [hstep] at h; cases h
      | some c1 =>
          rw [hstep] at h
          have hk1 := keys_mono_step G s hvalid ht pre post e c c1 (by rw [hs]) hr hstep k hk
          have hr1 : (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some c1 := by
            rw [List.foldlM_append, hr]; simp [hstep]
          exact ih (pre ++ [e]) c1 c' (by rw [hs]; simp) hr1 h k hk1

/-- The replay of every scheduled event up to and including `e`, from a successful full replay. -/
theorem split_replay (G : EventGraph) (sch : EventGraph) (c : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some c)
    (pre post : EventGraph) (e : Event) (hs : sch = pre ++ e :: post) :
    ∃ ctx ctx', pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx ∧
      replayOneEvent G ctx e = some ctx' ∧ post.foldlM (replayOneEvent G) ctx' = some c := by
  rw [hs, List.foldlM_append] at hf
  cases h1 : pre.foldlM (replayOneEvent G) emptyReplayContext with
  | none => rw [h1] at hf; cases hf
  | some ctx =>
      rw [h1] at hf
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons] at hf
      cases h2 : replayOneEvent G ctx e with
      | none => rw [h2] at hf; cases hf
      | some ctx' =>
          rw [h2] at hf
          exact ⟨ctx, ctx', rfl, h2, hf⟩

/-! ## Forward passages -/

/-- A forward passage: each event's only parent is the previous one, and it
    inserts directly after the previous character. -/
def ForwardPassage : List Event → Prop
  | [] => True
  | [e] => ∃ i v, e.op = .insert i v
  | a :: b :: rest => b.parents = [a.id] ∧
      (∃ i va vb, a.op = .insert i va ∧ b.op = .insert (i + 1) vb) ∧ ForwardPassage (b :: rest)

theorem forwardPassage_insert : ∀ (P : List Event), ForwardPassage P → ∀ e ∈ P, ∃ i v, e.op = .insert i v := by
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

/-- Every insertion event of a successfully replayed valid graph has its
    record in the final state. -/
theorem insert_record_final (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) (e : Event) (he : e ∈ G)
    (i : Nat) (v : Char) (hop : e.op = .insert i v) :
    e.id ∈ c.merge.items.map MergeItem.id := by
  have ht := topoOrder_of_schedule G sch hsch
  obtain ⟨pre, post, hs⟩ := List.append_of_mem ((mem_schedule_iff G sch hvalid hsch e).mpr he)
  obtain ⟨ctx, ctx', hr, hstep, hpost⟩ := split_replay G sch c hf pre post e hs
  have hm := walk_step_forward G sch pre post e ctx ctx' hvalid ht hs hr hstep
  have hm' : applyNewInsertion (stepState G ctx e) e.id i v = some ctx'.merge := by
    simpa [applyNewEvent, hop] using hm
  obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
  have hgle := (prepareGapIndex_spec _ _ _ hgap).1
  have hd := scanInsertionGap_le _ (newRecord (stepState G ctx e).items e.id v gap) gap hgle
  let n := newRecord (stepState G ctx e).items e.id v gap
  have hn : (n.id, n.originLeft, n.rightParent) ∈ keysOf ctx'.merge.items := by
    apply (mem_keysOf _ _).mpr
    refine ⟨n, ?_, rfl⟩
    rw [hitems, insertIdx_take_drop _ _ _ hd]; simp [n]
  have hr' : (pre ++ [e]).foldlM (replayOneEvent G) emptyReplayContext = some ctx' := by
    rw [List.foldlM_append, hr]; simp [hstep]
  have := keys_persist G sch hvalid ht post (pre ++ [e]) ctx' c (by rw [hs]; simp) hr' hpost _ hn
  obtain ⟨x, hx, hxk⟩ := (mem_keysOf _ _).mp this
  exact List.mem_map.mpr ⟨x, hx, congrArg Prod.fst hxk⟩

/-- **Forward passages are tree chains** in the final record list. -/
theorem forwardPassage_treeChain (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (c : ReplayContext)
    (hf : sch.foldlM (replayOneEvent G) emptyReplayContext = some c) :
    ∀ (P : List Event), ForwardPassage P → (∀ e ∈ P, e ∈ G) →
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
          obtain ⟨x, hx, hxid, hxol, hxrp⟩ := forward_step_record G hvalid c.merge hG sch hsch pre post
            a b hs ctx ctx' hr hstep haG hpar i va vb hia hib
          have hr' : (pre ++ [b]).foldlM (replayOneEvent G) emptyReplayContext = some ctx' := by
            rw [List.foldlM_append, hr]; simp [hstep]
          have hk := keys_persist G sch hvalid ht post (pre ++ [b]) ctx' c (by rw [hs]; simp) hr' hpost
            _ ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
          obtain ⟨y, hy, hyk⟩ := (mem_keysOf _ _).mp hk
          simp only [Prod.mk.injEq] at hyk
          obtain ⟨hyid, hyol, hyrp⟩ := hyk
          show treePar (OLf c.merge.items) (RPf c.merge.items) b.id = some a.id
          rw [← hxid, ← hyid]
          unfold treePar OLf RPf
          rw [itemOf_mem _ hnd y hy, hyrp, hxrp, hyol, hxol]

/-- **Concurrent forward passages are not interleaved**, in the global record
    order and in the visible document. It suffices that the two *first*
    characters are concurrent. Contiguity is not claimed. -/
theorem concurrent_forward_passages_nonInterleaved (G : EventGraph) (hvalid : StructurallyValid G)
    (s : MergeState) (hs : replayEgWalkerState G = some s) (p q : Event) (P Q : List Event)
    (hP : ForwardPassage (p :: P)) (hQ : ForwardPassage (q :: Q))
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
          have hmem : ∀ (R : List Event), ForwardPassage R → (∀ e ∈ R, e ∈ G) →
              ∀ y ∈ R.map Event.id, y ∈ c.merge.items.map MergeItem.id := by
            intro R hR hRG y hy
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
            obtain ⟨i, v, hop⟩ := forwardPassage_insert R hR e he
            exact insert_record_final G hvalid sch hsch c hf' e (hRG e he) i v hop
          exact concurrent_passages_nonInterleaved G hvalid c.merge hs p.id q.id
            (P.map Event.id) (Q.map Event.id)
            (forwardPassage_treeChain G hvalid sch hsch c hf' (p :: P) hP hPG)
            (forwardPassage_treeChain G hvalid sch hsch c hf' (q :: Q) hQ hQG)
            (hmem _ hP hPG) (hmem _ hQ hQG) hpq hconc

end EgWalker
