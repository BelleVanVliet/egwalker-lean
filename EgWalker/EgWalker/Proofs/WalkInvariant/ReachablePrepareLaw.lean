import EgWalker.Proofs.Causal.TopoOrder
import EgWalker.Proofs.Replay.RecordedDeletionTransitions
import EgWalker.Proofs.WalkInvariant.ReachableReplayLaw

/-!
# The prepare-version law on causally closed reachable contexts

## A. The previous obligation is false as stated

`ReachableScheduledPrepareCountLaw` quantifies over *every* context whose
counts match its `prepareVersion`, but does not require that version to be
causally closed. We give a machine-checked counterexample: version `[D]`
where `D` deletes `A`, but `A ∉ [D]`. Advancing `A` yields count 1 while the
expected count for the parent version `{A, D}` is 2.

## B–E. The corrected law

`closed_prepare_count_law` proves the law under the additional invariants
that every *reachable* context satisfies (proved in `ReplayWalkInvariant`):

* the prepare version consists of applied events and is closed under the
  executable causal closure of each member;
* every recorded deletion targets an ID in its deleter's causal parent version;
* deletion records are unique and name applied deletion events;
* every item names an applied insertion event.

Mathematical summary: retreat and advance each change the version by one
event. For a deletion step, only its unique target's count changes, by
exactly one. For an insertion retreat, the item leaves the version (count 0).
For an insertion advance, we must show no recorded deletion of it is in the
current version: such a deletion `d` is a causal descendant of the
insertion `e`. If `d` were in the old version, closure would put `e` there
too, contradicting the selection of `e`. If `d` had been advanced earlier,
`d` would precede `e` in `applied`, contradicting topological order.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## A. Counterexample to the unrestricted reachable law -/

def cxIdA : EventId := ⟨1, 0⟩
def cxIdD : EventId := ⟨1, 1⟩
def cxIdN : EventId := ⟨1, 2⟩
def cxEventA : Event := { id := cxIdA, parents := [], op := .insert 0 'a' }
def cxEventD : Event := { id := cxIdD, parents := [cxIdA], op := .delete 0 }
def cxEventN : Event := { id := cxIdN, parents := [cxIdD], op := .insert 0 'b' }
def cxGraph : EventGraph := [cxEventA, cxEventD, cxEventN]
def cxItem : MergeItem :=
  { id := cxIdA, value := 'a', prepareCount := 0, effectVisible := false }
def cxRecord : RecordedDeletion := { deletionId := cxIdD, targetId := cxIdA }
/-- An unreachable context: its version `[D]` is not causally closed. -/
def cxCtx : ReplayContext :=
  { merge := { items := [cxItem], deletions := [cxRecord] },
    applied := [cxEventA, cxEventD], prepareVersion := [cxIdD] }
def cxPrepared : MergeState :=
  { items := [{ cxItem with prepareCount := 1 }], deletions := [cxRecord] }

theorem reachableScheduledPrepareCountLaw_not_unconditionally_true :
    ¬ ReachableScheduledPrepareCountLaw cxGraph cxGraph := by
  intro hlaw
  have hinv : ReplayPrepareInvariant cxCtx := by
    intro item hitem
    simp only [cxCtx, List.mem_singleton] at hitem
    subst hitem
    decide
  have hhist : ReplayContextHasFullHistory cxCtx := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro item hitem
      simp only [cxCtx, List.mem_singleton] at hitem
      subst hitem
      exact ⟨cxEventA, by simp [cxCtx], rfl, 0, 'a', rfl⟩
    · intro r hr
      simp only [cxCtx, List.mem_singleton] at hr
      subst hr
      exact ⟨cxItem, by simp [cxCtx], rfl⟩
    · intro r hr
      simp only [cxCtx, List.mem_singleton] at hr
      subst hr
      exact ⟨cxEventD, by simp [cxCtx], rfl⟩
  have hrun : prepareForEvent cxCtx.merge cxGraph cxCtx.applied
      cxCtx.prepareVersion cxEventN = some cxPrepared := by
    rfl
  have hm := hlaw [cxEventA, cxEventD] [] cxEventN cxCtx cxPrepared rfl rfl
    hinv hhist hrun
  have h := hm { cxItem with prepareCount := 1 } (by simp [cxPrepared])
  revert h
  decide

/-! ## B. Version membership and counting -/

theorem expected_congr (s : MergeState) (V₁ V₂ : List EventId) (h : VerEq V₁ V₂)
    (x : MergeItem) :
    expectedPrepareCount s V₁ x = expectedPrepareCount s V₂ x := by
  unfold expectedPrepareCount
  rw [h x.id]
  have : (fun d : RecordedDeletion =>
        V₁.contains d.deletionId && (d.targetId == x.id)) =
      (fun d => V₂.contains d.deletionId && (d.targetId == x.id)) := by
    funext d; rw [h]
  rw [this]

theorem matches_congr (s : MergeState) (V₁ V₂ : List EventId)
    (hm : PrepareStateMatchesVersion s V₁) (h : VerEq V₁ V₂) :
    PrepareStateMatchesVersion s V₂ := by
  intro x hx
  rw [hm x hx, expected_congr s V₁ V₂ h]

theorem expected_same_deletions (s s' : MergeState) (V : List EventId)
    (h : s'.deletions = s.deletions) (x : MergeItem) :
    expectedPrepareCount s' V x = expectedPrepareCount s V x := by
  unfold expectedPrepareCount; rw [h]

/-- Adding a fresh ID `a` to a version adds exactly the records with ID `a`. -/
theorem count_cons_version (L : List RecordedDeletion) (cur : List EventId)
    (a t : EventId) (hfresh : cur.contains a = false) :
    (L.filter (fun d => (a :: cur).contains d.deletionId && (d.targetId == t))).length =
      (L.filter (fun d => cur.contains d.deletionId && (d.targetId == t))).length +
      (L.filter (fun d => (d.deletionId == a) && (d.targetId == t))).length := by
  apply filter_length_or
  · intro d _
    rw [contains_cons_eid, beq_eq_decide_eid d.deletionId a]
    cases decide (d.deletionId = a) <;> cases cur.contains d.deletionId <;>
      cases (d.targetId == t) <;> rfl
  · intro d _ hq
    rw [Bool.and_eq_true] at hq
    have hne : d.deletionId ≠ a := by
      intro h; rw [h, hfresh] at hq; exact Bool.false_ne_true hq.1
    rw [beq_eq_decide_eid]; simp [hne]

theorem no_record_count (L : List RecordedDeletion) (a t : EventId)
    (h : ∀ d ∈ L, d.deletionId ≠ a) :
    (L.filter (fun d => (d.deletionId == a) && (d.targetId == t))).length = 0 := by
  apply filter_length_zero_of
  intro d hd
  have : (d.deletionId == a) = false := by
    rw [beq_eq_decide_eid]; simp [h d hd]
  simp [this]

theorem unique_record_count (L : List RecordedDeletion)
    (hnd : (L.map RecordedDeletion.deletionId).Nodup)
    (r : RecordedDeletion) (hr : r ∈ L) (t : EventId) :
    (L.filter (fun d => (d.deletionId == r.deletionId) && (d.targetId == t))).length =
      if r.targetId = t then 1 else 0 := by
  induction L with
  | nil => cases hr
  | cons d rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hr with hrd | hrest
      · subst hrd
        have hnone : ∀ d' ∈ rest, d'.deletionId ≠ r.deletionId := by
          intro d' hd' heq
          exact hnd.1 (List.mem_map.mpr ⟨d', hd', heq⟩)
        have h0 := no_record_count rest r.deletionId t hnone
        have hself : (r.deletionId == r.deletionId) = true := (eid_beq_iff _ _).mpr rfl
        by_cases ht : r.targetId = t
        · have htb : (r.targetId == t) = true := (eid_beq_iff _ _).mpr ht
          rw [List.filter_cons, ite_eq_left (by rw [hself, htb]; rfl), List.length_cons, h0,
            ite_eq_left ht]
        · have htb : (r.targetId == t) = false := by
            rw [beq_eq_decide_eid]; simp [ht]
          rw [List.filter_cons, ite_eq_right (by rw [hself, htb]; simp), h0, ite_eq_right ht]
      · have hne : d.deletionId ≠ r.deletionId := by
          intro heq
          exact hnd.1 (heq ▸ List.mem_map.mpr ⟨r, hrest, rfl⟩)
        have hdb : (d.deletionId == r.deletionId) = false := by
          rw [beq_eq_decide_eid]; simp [hne]
        simp only [List.filter_cons, hdb, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ih hnd.2 hrest

/-- Expected counts after adding a fresh non-item ID to the version. -/
theorem expected_cons_version (s : MergeState) (cur : List EventId)
    (a : EventId) (x : MergeItem)
    (hfresh : cur.contains a = false) (hx : x.id ≠ a) :
    expectedPrepareCount s (a :: cur) x =
      expectedPrepareCount s cur x +
        (if cur.contains x.id then
          (s.deletions.filter (fun d =>
            (d.deletionId == a) && (d.targetId == x.id))).length
        else 0) := by
  unfold expectedPrepareCount
  have hcx : (a :: cur).contains x.id = cur.contains x.id := by
    rw [contains_cons_eid]; simp [hx]
  rw [hcx]
  cases hc : cur.contains x.id
  · simp
  · simp only [ite_true]
    rw [count_cons_version s.deletions cur a x.id hfresh]
    omega

/-! ## C. Single retreat/advance steps -/

/-- Invariants of a merge state that prepare steps never change. -/
structure PrepCtx (applied : EventGraph) (s : MergeState) : Prop where
  uniq : (applied.map Event.id).Nodup
  prov : InsertionItemProvenance applied s
  dels : ∀ r ∈ s.deletions, ∃ d ∈ applied, d.id = r.deletionId ∧
    ∃ i, d.op = .delete i
  uniqDel : UniqueRecordedDeletionIds s

theorem PrepCtx.item_ne_del {applied s} (hc : PrepCtx applied s)
    (x : MergeItem) (hx : x ∈ s.items) (e : Event) (he : e ∈ applied)
    (i : Nat) (hop : e.op = .delete i) : x.id ≠ e.id := by
  intro heq
  obtain ⟨f, hf, hfid, j, v, hfop⟩ := hc.prov x hx
  have : f = e := event_eq_of_id_in applied hc.uniq f e hf he (hfid.trans heq)
  subst this
  rw [hop] at hfop
  cases hfop

theorem PrepCtx.rec_ne_ins {applied s} (hc : PrepCtx applied s)
    (r : RecordedDeletion) (hr : r ∈ s.deletions) (e : Event) (he : e ∈ applied)
    (i : Nat) (v : Char) (hop : e.op = .insert i v) : r.deletionId ≠ e.id := by
  intro heq
  obtain ⟨d, hd, hdid, j, hdop⟩ := hc.dels r hr
  have : d = e := event_eq_of_id_in applied hc.uniq d e hd he (hdid.trans heq)
  subst this
  rw [hop] at hdop
  cases hdop

/-- Prepare steps keep the deletion log and only rewrite item records in place. -/
def SameShape (s s' : MergeState) : Prop :=
  s'.deletions = s.deletions ∧ ∀ y ∈ s'.items, ∃ x ∈ s.items, x.id = y.id

theorem PrepCtx.of_sameShape {applied s s'} (hc : PrepCtx applied s)
    (h : SameShape s s') : PrepCtx applied s' where
  uniq := hc.uniq
  prov := by
    intro y hy
    obtain ⟨x, hx, hxid⟩ := h.2 y hy
    obtain ⟨f, hf, hfid, rest⟩ := hc.prov x hx
    exact ⟨f, hf, hfid.trans hxid, rest⟩
  dels := by rw [h.1]; exact hc.dels
  uniqDel := by unfold UniqueRecordedDeletionIds; rw [h.1]; exact hc.uniqDel

theorem sameShape_trans {s₁ s₂ s₃ : MergeState} (h₁ : SameShape s₁ s₂)
    (h₂ : SameShape s₂ s₃) : SameShape s₁ s₃ := by
  refine ⟨h₂.1.trans h₁.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := h₂.2 y hy
  obtain ⟨w, hw, hwx⟩ := h₁.2 x hx
  exact ⟨w, hw, hwx.trans hxy⟩

theorem map_replace_sameShape (s s' : MergeState) (it : MergeItem) (c : Nat)
    (hitems : s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x))
    (hdel : s'.deletions = s.deletions) : SameShape s s' := by
  refine ⟨hdel, ?_⟩
  intro y hy
  rw [hitems] at hy
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
  refine ⟨x, hx, ?_⟩
  rw [← hxy]
  cases h : x.id == it.id
  · simp
  · simp only [ite_true]
    exact ((eid_beq_iff _ _).mp h)

/-- Whole-state count invariant after replacing one record. -/
theorem matches_after_map (s s' : MergeState) (V V' : List EventId)
    (it : MergeItem) (c : Nat)
    (hmatch : PrepareStateMatchesVersion s V)
    (hother : ∀ x ∈ s.items, x.id ≠ it.id →
      expectedPrepareCount s V' x = expectedPrepareCount s V x)
    (htarget : c = expectedPrepareCount s V' it)
    (hitems : s'.items = s.items.map (fun x =>
      if x.id == it.id then { it with prepareCount := c } else x))
    (hdel : s'.deletions = s.deletions) :
    PrepareStateMatchesVersion s' V' := by
  intro y hy
  rw [expected_same_deletions s s' V' hdel]
  rw [hitems] at hy
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
  subst hxy
  cases h : x.id == it.id
  · have hne : x.id ≠ it.id := by
      intro heq; rw [(eid_beq_iff _ _).mpr heq] at h; cases h
    simp only [Bool.false_eq_true, ite_false]
    rw [hother x hx hne]
    exact hmatch x hx
  · simp only [ite_true]
    exact htarget

theorem mem_of_findMergeItem (items : MergeItems) (id : EventId) (it : MergeItem)
    (h : findMergeItem items id = some it) : it ∈ items :=
  findMergeItem_returns_member items id it h

/-- Retreating an applied insertion that is in the current version. -/
theorem retreat_insertion_step (applied : EventGraph) (s s' : MergeState)
    (cur : List EventId) (e : Event) (i : Nat) (v : Char)
    (he : e ∈ applied) (hop : e.op = .insert i v) (hc : PrepCtx applied s)
    (hmatch : PrepareStateMatchesVersion s cur) (hin : cur.contains e.id = true)
    (hrun : retreatAppliedEvent s e = some s') :
    PrepareStateMatchesVersion s' (cur.filter (fun y => !(y == e.id))) ∧
      SameShape s s' := by
  have hrun' : ∃ items, retreatInsertion s.items e.id = some items ∧
      s' = { s with items := items } := by
    unfold retreatAppliedEvent at hrun
    rw [hop] at hrun
    cases h : retreatInsertion s.items e.id with
    | none => simp [h] at hrun
    | some items =>
        simp [h] at hrun
        exact ⟨items, rfl, hrun.symm⟩
  obtain ⟨items, hri, hs'⟩ := hrun'
  cases hf : findMergeItem s.items e.id with
  | none => simp [retreatInsertion, hf] at hri
  | some it =>
      have hitid : it.id = e.id := findMergeItem_some_id _ _ _ hf
      have hmap := retreatInsertion_sets_count_zero s.items items e.id it hf hri
      subst hs'
      let cur' := cur.filter (fun y => !(y == e.id))
      have hfresh' : cur'.contains e.id = false := by
        rw [contains_filter]; simp [(eid_beq_iff e.id e.id).mpr rfl]
      have hveq : VerEq cur (e.id :: cur') := by
        intro y
        rw [contains_cons_eid, contains_filter, beq_eq_decide_eid]
        by_cases hy : y = e.id
        · subst hy; simp [hin]
        · simp [hy]
      have hnorec : ∀ d ∈ s.deletions, d.deletionId ≠ e.id :=
        fun d hd => hc.rec_ne_ins d hd e he i v hop
      have hsh : SameShape s { s with items := items } :=
        map_replace_sameShape s _ it 0 hmap rfl
      refine ⟨matches_after_map s _ cur cur' it 0 hmatch ?_ ?_ hmap rfl, hsh⟩
      · intro x _ hx
        rw [hitid] at hx
        rw [expected_congr s cur (e.id :: cur') hveq x,
          expected_cons_version s cur' e.id x hfresh' hx,
          no_record_count s.deletions e.id x.id hnorec]
        simp
      · unfold expectedPrepareCount
        rw [hitid, hfresh']
        simp

/-- Retreating an applied deletion that is in the current version. -/
theorem retreat_deletion_step (applied : EventGraph) (s s' : MergeState)
    (cur : List EventId) (e : Event) (i : Nat)
    (he : e ∈ applied) (hop : e.op = .delete i) (hc : PrepCtx applied s)
    (hmatch : PrepareStateMatchesVersion s cur) (hin : cur.contains e.id = true)
    (hrun : retreatAppliedEvent s e = some s') :
    PrepareStateMatchesVersion s' (cur.filter (fun y => !(y == e.id))) ∧
      SameShape s s' := by
  have hrun' : retreatRecordedDeletion s e.id = some s' := by
    simpa [retreatAppliedEvent, hop] using hrun
  obtain ⟨t, it, hlook, hfind, hitems, hdels⟩ :=
    recordedRetreat_exact_map s s' e.id hrun'
  have hitid : it.id = t := findMergeItem_some_id _ _ _ hfind
  have hitmem : it ∈ s.items := mem_of_findMergeItem _ _ _ hfind
  obtain ⟨r, hr, hrid, hrt⟩ := recorded_deletion_lookup_has_witness s e.id t hlook
  let cur' := cur.filter (fun y => !(y == e.id))
  have hfresh' : cur'.contains e.id = false := by
    rw [contains_filter]; simp [(eid_beq_iff e.id e.id).mpr rfl]
  have hveq : VerEq cur (e.id :: cur') := by
    intro y
    rw [contains_cons_eid, contains_filter, beq_eq_decide_eid]
    by_cases hy : y = e.id
    · subst hy; simp [hin]
    · simp [hy]
  have key : ∀ x ∈ s.items, expectedPrepareCount s cur x =
      expectedPrepareCount s cur' x +
        (if cur'.contains x.id then (if t = x.id then 1 else 0) else 0) := by
    intro x hx
    rw [expected_congr s cur (e.id :: cur') hveq x,
      expected_cons_version s cur' e.id x hfresh' (hc.item_ne_del x hx e he i hop)]
    rw [← hrid, unique_record_count s.deletions hc.uniqDel r hr x.id, hrt]
  refine ⟨matches_after_map s s' cur cur' it (it.prepareCount - 1) hmatch ?_ ?_
    hitems hdels, map_replace_sameShape s s' it _ hitems hdels⟩
  · intro x hx hne
    have hk := key x hx
    have hne' : ¬ t = x.id := by rw [← hitid]; exact fun h => hne h.symm
    simp only [hne', ite_false] at hk
    split at hk <;> omega
  · have hk := key it hitmem
    have hcount := hmatch it hitmem
    rw [hitid, ite_eq_left (rfl : t = t)] at hk
    cases hct : cur'.contains t
    · have h0 : expectedPrepareCount s cur' it = 0 := by
        unfold expectedPrepareCount; rw [hitid, hct]; simp
      rw [hct] at hk
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hk
      omega
    · rw [hct, ite_eq_left rfl] at hk
      omega

/-- Advancing an applied insertion absent from the current version. The
    causal side condition `hnone` says no recorded deletion of it is present. -/
theorem advance_insertion_step (applied : EventGraph) (s s' : MergeState)
    (cur : List EventId) (e : Event) (i : Nat) (v : Char)
    (he : e ∈ applied) (hop : e.op = .insert i v) (hc : PrepCtx applied s)
    (hmatch : PrepareStateMatchesVersion s cur) (hfresh : cur.contains e.id = false)
    (hnone : ∀ r ∈ s.deletions, r.targetId = e.id → cur.contains r.deletionId = false)
    (hrun : advanceAppliedEvent s e = some s') :
    PrepareStateMatchesVersion s' (e.id :: cur) ∧ SameShape s s' := by
  have hrun' : ∃ items, advanceInsertion s.items e.id = some items ∧
      s' = { s with items := items } := by
    unfold advanceAppliedEvent at hrun
    rw [hop] at hrun
    cases h : advanceInsertion s.items e.id with
    | none => simp [h] at hrun
    | some items =>
        simp [h] at hrun
        exact ⟨items, rfl, hrun.symm⟩
  obtain ⟨items, hai, hs'⟩ := hrun'
  cases hf : findMergeItem s.items e.id with
  | none => simp [advanceInsertion, hf] at hai
  | some it =>
      have hitid : it.id = e.id := findMergeItem_some_id _ _ _ hf
      have hmap := advanceInsertion_sets_count_one s.items items e.id it hf hai
      subst hs'
      have hnorec : ∀ d ∈ s.deletions, d.deletionId ≠ e.id :=
        fun d hd => hc.rec_ne_ins d hd e he i v hop
      refine ⟨matches_after_map s _ cur (e.id :: cur) it 1 hmatch ?_ ?_ hmap rfl,
        map_replace_sameShape s _ it 1 hmap rfl⟩
      · intro x _ hx
        rw [hitid] at hx
        rw [expected_cons_version s cur e.id x hfresh hx,
          no_record_count s.deletions e.id x.id hnorec]
        simp
      · unfold expectedPrepareCount
        have hcon : (e.id :: cur).contains it.id = true := by
          rw [hitid, contains_cons_eid]; simp
        rw [hcon]
        simp only [ite_true]
        rw [filter_length_zero_of]
        intro d hd
        cases ht : d.targetId == it.id
        · simp
        · have ht' : d.targetId = e.id := hitid ▸ (eid_beq_iff _ _).mp ht
          have h1 := hnone d hd ht'
          have h2 : decide (d.deletionId = e.id) = false := by simp [hnorec d hd]
          simp [List.contains_cons, h1, beq_eq_decide_eid, hnorec d hd]

/-- Advancing an applied deletion absent from the current version. -/
theorem advance_deletion_step (applied : EventGraph) (s s' : MergeState)
    (cur : List EventId) (e : Event) (i : Nat)
    (he : e ∈ applied) (hop : e.op = .delete i) (hc : PrepCtx applied s)
    (hmatch : PrepareStateMatchesVersion s cur) (hfresh : cur.contains e.id = false)
    (hrun : advanceAppliedEvent s e = some s') :
    PrepareStateMatchesVersion s' (e.id :: cur) ∧ SameShape s s' := by
  have hrun' : advanceRecordedDeletion s e.id = some s' := by
    simpa [advanceAppliedEvent, hop] using hrun
  obtain ⟨t, it, hlook, hfind, hitems, hdels⟩ :=
    recordedAdvance_exact_map s s' e.id hrun'
  obtain ⟨t₂, it₂, hlook₂, hfind₂, _, _, hpos⟩ :=
    recordedAdvance_target_guard s s' e.id hrun'
  have htt : t₂ = t := by rw [hlook] at hlook₂; exact (Option.some.inj hlook₂).symm
  subst htt
  have hii : it₂ = it := by rw [hfind] at hfind₂; exact (Option.some.inj hfind₂).symm
  subst hii
  have hitid : it₂.id = t₂ := findMergeItem_some_id _ _ _ hfind
  have hitmem : it₂ ∈ s.items := mem_of_findMergeItem _ _ _ hfind
  obtain ⟨r, hr, hrid, hrt⟩ := recorded_deletion_lookup_has_witness s e.id t₂ hlook
  have key : ∀ x ∈ s.items, expectedPrepareCount s (e.id :: cur) x =
      expectedPrepareCount s cur x +
        (if cur.contains x.id then (if t₂ = x.id then 1 else 0) else 0) := by
    intro x hx
    rw [expected_cons_version s cur e.id x hfresh (hc.item_ne_del x hx e he i hop)]
    rw [← hrid, unique_record_count s.deletions hc.uniqDel r hr x.id, hrt]
  refine ⟨matches_after_map s s' cur (e.id :: cur) it₂ (it₂.prepareCount + 1) hmatch
    ?_ ?_ hitems hdels, map_replace_sameShape s s' it₂ _ hitems hdels⟩
  · intro x hx hne
    have hk := key x hx
    have hne' : ¬ t₂ = x.id := by rw [← hitid]; exact fun h => hne h.symm
    simp only [hne', ite_false] at hk
    split at hk <;> omega
  · have hk := key it₂ hitmem
    have hcount := hmatch it₂ hitmem
    rw [hitid, ite_eq_left (rfl : t₂ = t₂)] at hk
    cases hct : cur.contains t₂
    · have h0 : expectedPrepareCount s cur it₂ = 0 := by
        unfold expectedPrepareCount; rw [hitid, hct]; simp
      omega
    · rw [hct, ite_eq_left rfl] at hk
      omega

/-! ## D. Folding over the retreat and advance schedules -/

theorem retreat_fold (applied : EventGraph) :
    ∀ (L : EventGraph) (s s' : MergeState) (cur : List EventId),
      (∀ e ∈ L, e ∈ applied) → (L.map Event.id).Nodup →
      (∀ e ∈ L, cur.contains e.id = true) →
      PrepCtx applied s → PrepareStateMatchesVersion s cur →
      L.foldlM retreatAppliedEvent s = some s' →
      SameShape s s' ∧
        ∀ V', (∀ y, V'.contains y =
          (cur.contains y && !((L.map Event.id).contains y))) →
        PrepareStateMatchesVersion s' V' := by
  intro L
  induction L with
  | nil =>
      intro s s' cur _ _ _ _ hmatch hrun
      simp only [List.foldlM_nil] at hrun
      cases hrun
      refine ⟨⟨rfl, fun y hy => ⟨y, hy, rfl⟩⟩, ?_⟩
      intro V' hV'
      apply matches_congr s cur V' hmatch
      intro y; rw [hV' y]; simp
  | cons e rest ih =>
      intro s s' cur hsub hnd hin hc hmatch hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : retreatAppliedEvent s e with
      | none => simp [hstep] at hrun
      | some s₁ =>
          rw [hstep] at hrun
          change rest.foldlM retreatAppliedEvent s₁ = some s' at hrun
          have he := hsub e (List.mem_cons_self ..)
          have hein := hin e (List.mem_cons_self ..)
          have hstepRes : PrepareStateMatchesVersion s₁
              (cur.filter (fun y => !(y == e.id))) ∧ SameShape s s₁ := by
            cases hop : e.op with
            | insert i v =>
                exact retreat_insertion_step applied s s₁ cur e i v he hop hc
                  hmatch hein hstep
            | delete i =>
                exact retreat_deletion_step applied s s₁ cur e i he hop hc
                  hmatch hein hstep
          rw [List.map_cons, List.nodup_cons] at hnd
          have hin₁ : ∀ e' ∈ rest,
              (cur.filter (fun y => !(y == e.id))).contains e'.id = true := by
            intro e' he'
            rw [contains_filter, hin e' (List.mem_cons_of_mem _ he'), beq_eq_decide_eid]
            have : e'.id ≠ e.id := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
            simp [this]
          obtain ⟨hsh, hres⟩ := ih s₁ s' _
            (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hnd.2 hin₁
            (hc.of_sameShape hstepRes.2) hstepRes.1 hrun
          refine ⟨sameShape_trans hstepRes.2 hsh, ?_⟩
          intro V' hV'
          apply hres V'
          intro y
          rw [hV' y, contains_filter, List.map_cons, contains_cons_eid, beq_eq_decide_eid]
          cases (cur.contains y) <;> cases ((rest.map Event.id).contains y) <;> simp

theorem advance_fold (applied : EventGraph) :
    ∀ (L : EventGraph) (s s' : MergeState) (cur : List EventId),
      (∀ e ∈ L, e ∈ applied) → (L.map Event.id).Nodup →
      (∀ e ∈ L, cur.contains e.id = false) →
      (∀ pre e post, L = pre ++ e :: post → ∀ i v, e.op = .insert i v →
        ∀ r ∈ s.deletions, r.targetId = e.id →
          cur.contains r.deletionId = false ∧ r.deletionId ∉ pre.map Event.id) →
      PrepCtx applied s → PrepareStateMatchesVersion s cur →
      L.foldlM advanceAppliedEvent s = some s' →
      SameShape s s' ∧
        ∀ V', (∀ y, V'.contains y =
          (cur.contains y || (L.map Event.id).contains y)) →
        PrepareStateMatchesVersion s' V' := by
  intro L
  induction L with
  | nil =>
      intro s s' cur _ _ _ _ _ hmatch hrun
      simp only [List.foldlM_nil] at hrun
      cases hrun
      refine ⟨⟨rfl, fun y hy => ⟨y, hy, rfl⟩⟩, ?_⟩
      intro V' hV'
      apply matches_congr s cur V' hmatch
      intro y; rw [hV' y]; simp
  | cons e rest ih =>
      intro s s' cur hsub hnd hfresh hnone hc hmatch hrun
      simp only [List.foldlM_cons] at hrun
      cases hstep : advanceAppliedEvent s e with
      | none => simp [hstep] at hrun
      | some s₁ =>
          rw [hstep] at hrun
          change rest.foldlM advanceAppliedEvent s₁ = some s' at hrun
          have he := hsub e (List.mem_cons_self ..)
          have hef := hfresh e (List.mem_cons_self ..)
          have hstepRes : PrepareStateMatchesVersion s₁ (e.id :: cur) ∧
              SameShape s s₁ := by
            cases hop : e.op with
            | insert i v =>
                exact advance_insertion_step applied s s₁ cur e i v he hop hc
                  hmatch hef
                  (fun r hr ht => (hnone [] e rest rfl i v hop r hr ht).1) hstep
            | delete i =>
                exact advance_deletion_step applied s s₁ cur e i he hop hc
                  hmatch hef hstep
          rw [List.map_cons, List.nodup_cons] at hnd
          have hfresh₁ : ∀ e' ∈ rest, (e.id :: cur).contains e'.id = false := by
            intro e' he'
            rw [contains_cons_eid, hfresh e' (List.mem_cons_of_mem _ he')]
            have : e'.id ≠ e.id := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
            simp [this]
          have hnone₁ : ∀ pre e' post, rest = pre ++ e' :: post → ∀ i v,
              e'.op = .insert i v → ∀ r ∈ s₁.deletions, r.targetId = e'.id →
                (e.id :: cur).contains r.deletionId = false ∧
                  r.deletionId ∉ pre.map Event.id := by
            intro pre e' post hsplit i v hop r hr ht
            rw [hstepRes.2.1] at hr
            have h := hnone (e :: pre) e' post (by rw [hsplit]; rfl) i v hop r hr ht
            refine ⟨?_, fun hm => h.2 (List.mem_cons_of_mem _ hm)⟩
            rw [contains_cons_eid, h.1]
            have : r.deletionId ≠ e.id := fun heq => h.2 (heq ▸ List.mem_cons_self ..)
            simp [this]
          obtain ⟨hsh, hres⟩ := ih s₁ s' (e.id :: cur)
            (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hnd.2 hfresh₁ hnone₁
            (hc.of_sameShape hstepRes.2) hstepRes.1 hrun
          refine ⟨sameShape_trans hstepRes.2 hsh, ?_⟩
          intro V' hV'
          apply hres V'
          intro y
          rw [hV' y, contains_cons_eid, List.map_cons, contains_cons_eid]
          cases (cur.contains y) <;> cases ((rest.map Event.id).contains y) <;>
            cases decide (y = e.id) <;> simp

/-! ## E. The corrected prepare law -/

/-- Scheduled order is topological for executable causal closure. -/
theorem schedule_prefix_closure (graph schedule done future : EventGraph)
    (next : Event) (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hsplit : schedule = done ++ next :: future)
    (a₁ a₂ : EventGraph) (d : Event) (hdone : done = a₁ ++ d :: a₂) :
    ∀ x ∈ parentVersionIds graph d, x ∈ a₁.map Event.id := by
  have hsplit' : schedule = a₁ ++ d :: (a₂ ++ next :: future) := by
    rw [hsplit, hdone]; simp
  have hall := topo_parentVersion_available graph schedule a₁
    (a₂ ++ next :: future) d hvalid hsched hsplit'
  intro x hx
  have := List.all_eq_true.mp hall x hx
  obtain ⟨earlier, hearlier, hbeq⟩ := List.any_eq_true.mp this
  exact List.mem_map.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mp hbeq⟩

/-- **Corrected prepare-version law (A1).** On a causally closed context at a
    schedule position, a successful version change reaches exactly the
    prepare counts of the next event's parent version. -/
theorem closed_prepare_count_law (graph schedule done future : EventGraph)
    (next : Event) (s prepared : MergeState) (V : List EventId)
    (hvalid : StructurallyValid graph)
    (hsched : TopoOrder graph schedule)
    (hsplit : schedule = done ++ next :: future)
    (hc : PrepCtx done s) (hmatch : PrepareStateMatchesVersion s V)
    (hVapplied : ∀ y ∈ V, y ∈ done.map Event.id)
    (hVclosed : ∀ d ∈ done, d.id ∈ V → ∀ x ∈ parentVersionIds graph d, x ∈ V)
    (hcausal : ∀ r ∈ s.deletions, ∃ d ∈ done, d.id = r.deletionId ∧
      r.targetId ∈ parentVersionIds graph d)
    (hrun : changePrepareVersion s done V (parentVersionIds graph next) =
      some prepared) :
    PrepareStateMatchesVersion prepared (parentVersionIds graph next) ∧
      SameShape s prepared := by
  -- notation
  generalize hW : parentVersionIds graph next = W at hrun ⊢
  let p : Event → Bool := fun e => V.contains e.id && !(W.contains e.id)
  let q : Event → Bool := fun e => W.contains e.id && !(V.contains e.id)
  have hWdone : ∀ y ∈ W, y ∈ done.map Event.id := by
    have hall := topo_parentVersion_available graph schedule done
      future next hvalid hsched hsplit
    rw [hW] at hall
    intro y hy
    obtain ⟨earlier, hearlier, hbeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    exact List.mem_map.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mp hbeq⟩
  have hnodupFilter : ∀ f : Event → Bool, ((done.filter f).map Event.id).Nodup :=
    fun f => hc.uniq.sublist ((List.filter_sublist).map Event.id)
  unfold changePrepareVersion at hrun
  cases hret : (eventsToRetreat done V W).foldlM
      (fun current event => retreatAppliedEvent current event) s with
  | none => simp [hret] at hrun
  | some s₁ =>
      simp only [hret, Option.bind_eq_bind, Option.bind_some] at hrun
      change (eventsToAdvance done V W).foldlM advanceAppliedEvent s₁ = some prepared at hrun
      have hR : eventsToRetreat done V W = (done.filter p).reverse := rfl
      have hA : eventsToAdvance done V W = done.filter q := rfl
      -- retreat phase
      have hRmem : ∀ e ∈ eventsToRetreat done V W, e ∈ done ∧ p e = true := by
        intro e he
        rw [hR, List.mem_reverse, List.mem_filter] at he
        exact he
      have hRnd : ((eventsToRetreat done V W).map Event.id).Nodup := by
        rw [hR, List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr (hnodupFilter p)
      obtain ⟨hsh₁, hres₁⟩ := retreat_fold done (eventsToRetreat done V W) s s₁ V
        (fun e he => (hRmem e he).1) hRnd
        (fun e he => by
          have := (hRmem e he).2
          simp only [p, Bool.and_eq_true] at this
          exact this.1)
        hc hmatch hret
      let V₁ := V.filter (fun y => !(((eventsToRetreat done V W).map Event.id).contains y))
      have hm₁ : PrepareStateMatchesVersion s₁ V₁ := hres₁ V₁ (fun y => by
        rw [contains_filter])
      have hc₁ : PrepCtx done s₁ := hc.of_sameShape hsh₁
      -- advance phase
      have hAmem : ∀ e ∈ eventsToAdvance done V W, e ∈ done ∧ q e = true := by
        intro e he
        rw [hA, List.mem_filter] at he
        exact he
      have hAfresh : ∀ e ∈ eventsToAdvance done V W, V₁.contains e.id = false := by
        intro e he
        have hq := (hAmem e he).2
        simp only [q, Bool.and_eq_true, Bool.not_eq_true'] at hq
        rw [contains_filter, hq.2]; rfl
      have hAnone : ∀ pre e post, eventsToAdvance done V W = pre ++ e :: post →
          ∀ i v, e.op = .insert i v → ∀ r ∈ s₁.deletions, r.targetId = e.id →
            V₁.contains r.deletionId = false ∧ r.deletionId ∉ pre.map Event.id := by
        intro pre e post hsplitA i v hop r hr ht
        rw [hsh₁.1] at hr
        obtain ⟨d₀, hd₀, hd₀id, htarget⟩ := hcausal r hr
        rw [ht] at htarget
        have hq : q e = true := (hAmem e (by rw [hsplitA]; simp)).2
        simp only [q, Bool.and_eq_true, Bool.not_eq_true'] at hq
        constructor
        · -- the deleter is not in the old version
          cases hv : V₁.contains r.deletionId
          · rfl
          · exfalso
            rw [contains_filter, Bool.and_eq_true] at hv
            have hdV : d₀.id ∈ V := by
              rw [hd₀id]; exact (contains_eq_true_iff _ _).mp hv.1
            have heV := hVclosed d₀ hd₀ hdV e.id htarget
            rw [(contains_eq_true_iff _ _).mpr heV] at hq
            cases hq.2
        · -- the deleter was not advanced before the insertion
          intro hpre
          obtain ⟨d, hd, hdid⟩ := List.mem_map.mp hpre
          rw [hA] at hsplitA
          obtain ⟨a₁, a₂, hdone, hea₂⟩ :=
            filter_split_order q done pre post d e hsplitA hd
          have hdmem : d ∈ done := by rw [hdone]; simp
          have hdd : d = d₀ := event_eq_of_id_in done hc.uniq d d₀ hdmem hd₀
            (hdid.trans hd₀id.symm)
          subst hdd
          have h₁ := schedule_prefix_closure graph schedule done future next hvalid
            hsched hsplit a₁ a₂ d hdone e.id htarget
          rw [hdone] at hc
          exact nodup_ids_disjoint a₁ a₂ d hc.uniq e.id h₁
            (List.mem_map.mpr ⟨e, hea₂, rfl⟩)
      have hAnd : ((eventsToAdvance done V W).map Event.id).Nodup := by
        rw [hA]; exact hnodupFilter q
      obtain ⟨hsh₂, hres₂⟩ := advance_fold done (eventsToAdvance done V W) s₁ prepared V₁
        (fun e he => (hAmem e he).1) hAnd hAfresh hAnone hc₁ hm₁ hrun
      refine ⟨hres₂ W ?_, sameShape_trans hsh₁ hsh₂⟩
      -- the final version has exactly the members of W
      intro y
      rw [contains_filter]
      cases hWy : W.contains y <;> cases hVy : V.contains y
      · -- y ∉ W, y ∉ V
        cases hAy : ((eventsToAdvance done V W).map Event.id).contains y
        · simp
        · obtain ⟨e, he, rfl⟩ := (ids_contains_iff _ _).mp hAy
          have := (hAmem e he).2
          simp [q, hWy] at this
      · -- y ∉ W, y ∈ V: y is retreated
        have hyd := hVapplied y ((contains_eq_true_iff _ _).mp hVy)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hyd
        have hRy : ((eventsToRetreat done V W).map Event.id).contains e.id = true := by
          apply (ids_contains_iff _ _).mpr
          refine ⟨e, ?_, rfl⟩
          rw [hR, List.mem_reverse, List.mem_filter]
          exact ⟨he, by simp [p, hVy, hWy]⟩
        cases hAy : ((eventsToAdvance done V W).map Event.id).contains e.id
        · simp [hRy]
        · obtain ⟨e', he', heq⟩ := (ids_contains_iff _ _).mp hAy
          have := (hAmem e' he').2
          simp [q, heq, hWy] at this
      · -- y ∈ W, y ∉ V: y is advanced
        have hyd := hWdone y ((contains_eq_true_iff _ _).mp hWy)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hyd
        have hAy : ((eventsToAdvance done V W).map Event.id).contains e.id = true := by
          apply (ids_contains_iff _ _).mpr
          refine ⟨e, ?_, rfl⟩
          rw [hA, List.mem_filter]
          exact ⟨he, by simp [q, hVy, hWy]⟩
        simp [hAy]
      · -- y ∈ W, y ∈ V: y stays
        cases hRy : ((eventsToRetreat done V W).map Event.id).contains y
        · simp
        · obtain ⟨e, he, rfl⟩ := (ids_contains_iff _ _).mp hRy
          have := (hRmem e he).2
          simp [p, hWy] at this

end EgWalker
