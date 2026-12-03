import EgWalker.Proofs.Fugue.InsertionTraversal
import EgWalker.Proofs.Simulation.ReplayFolds
import EgWalker.Proofs.Tombstone.TombstoneCompression

/-!
# The basic replay after a critical version

Every tombstone optimization (run compression, full clearing, once or
repeatedly) is proved by simulating the basic replay *after a critical
version*. This module collects the facts about the **basic replay alone**
that all of those simulations share; it says nothing about the optimized
replays.

Fix a topological schedule `pre ++ post` such that, after `pre`, the prepare
version contains all of `pre`, and every event of `post` has all of `pre` in
its causal past. Let `T` be the IDs of the records that are tombstones after
`pre` ("old tombstones") and `R ⊆ T` the IDs an optimization removes.

* `PreFacts`: static facts about `R`, `T` and the deletion log `D0` at the
  critical version (every old tombstone was deleted by an old event).
* `PostInv`: an invariant of every later basic context (old deletions stay
  logged; removed records are preceded by old tombstones and are never an
  origin of a new record; new deletions never target old tombstones; the
  prepare version keeps containing `pre`). Preserved by `postInv_step`.
* `TombSucc`: no new record directly follows an old tombstone. Preserved by
  `tombSucc_step`.
* `tomb_count`, `tomb_invisible`: old tombstones stay present, deleted in the
  prepare state (count ≥ 2), and invisible.
* `critical_setup_gen` establishes `PreFacts` and `PostInv` at a critical
  version; `critical_facts` / `critical_hyps` turn the executable test
  `criticalAfter` into the hypotheses `hbase`, `hfut`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

variable {G : EventGraph} {pre : EventGraph} {R T : List EventId} {D0 : List RecordedDeletion}

/-- Invariant of the basic replay after a critical prefix `pre`. -/
structure PostInv (pre : EventGraph) (R T : List EventId) (D0 : List RecordedDeletion)
    (b : ReplayContext) : Prop where
  dels0 : ∀ r ∈ D0, r ∈ b.merge.deletions
  adj : ∀ j y, b.merge.items[j]? = some y → y.id ∈ R →
    ∃ p, j ≥ 1 ∧ b.merge.items[j - 1]? = some p ∧ p.id ∈ T
  anch : ∀ x ∈ b.merge.items, x.id ∉ pre.map Event.id →
    OkOrigin R x.originLeft ∧ OkOrigin R x.rightParent
  delT : ∀ r ∈ b.merge.deletions, r.deletionId ∉ pre.map Event.id → r.targetId ∉ T
  base : ∀ x ∈ pre.map Event.id, x ∈ b.prepareVersion

/-- Static facts about `R`, `T` and the deletion log `D0` after `pre`. -/
structure PreFacts (pre : EventGraph) (R T : List EventId) (D0 : List RecordedDeletion) : Prop where
  RT : ∀ x ∈ R, x ∈ T
  Tpre : ∀ x ∈ T, x ∈ pre.map Event.id
  Tdel : ∀ t ∈ T, ∃ r ∈ D0, r.targetId = t ∧ r.deletionId ∈ pre.map Event.id

/-- Old tombstones are present and prepare-invisible in every later prepared state. -/
theorem tomb_count (hF : PreFacts pre R T D0) (b : ReplayContext) (hI : PostInv pre R T D0 b)
    (e : Event) (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (x : MergeItem) (hx : x ∈ (stepState G b e).items) (hxT : x.id ∈ T) : x.prepareCount ≥ 2 := by
  obtain ⟨x', _, hid, _, _, hc⟩ := mem_normalize _ _ _ x hx
  rw [hc]
  unfold expectedCountOf
  have hW : (parentVersionIds G e).contains x'.id = true :=
    contains_of_mem (hfut _ (hF.Tpre _ (hid ▸ hxT)))
  rw [hW]
  simp only [ite_true]
  obtain ⟨r, hr, hrt, hrd⟩ := hF.Tdel _ (hid ▸ hxT)
  have hmem : r ∈ b.merge.deletions.filter (fun d =>
      (parentVersionIds G e).contains d.deletionId && (d.targetId == x'.id)) := by
    apply List.mem_filter.mpr
    refine ⟨hI.dels0 r hr, ?_⟩
    rw [contains_of_mem (hfut _ hrd), Bool.true_and, hrt]
    exact (eid_beq_iff _ _).mpr rfl
  have := List.length_pos_of_mem hmem
  omega

/-- Records of `pre` have positive count in every later prepared state. -/
theorem old_count_pos (b : ReplayContext) (e : Event)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (x : MergeItem) (hx : x ∈ (stepState G b e).items) (hc0 : x.prepareCount = 0) :
    x.id ∉ pre.map Event.id := by
  intro hm
  obtain ⟨x', _, hid, _, _, hc⟩ := mem_normalize _ _ _ x hx
  rw [hc] at hc0
  unfold expectedCountOf at hc0
  rw [contains_of_mem (hid ▸ hfut _ hm)] at hc0
  simp at hc0

theorem stepState_getElem (b : ReplayContext) (e : Event) (j : Nat) :
    ((stepState G b e).items[j]?).map MergeItem.id = (b.merge.items[j]?).map MergeItem.id := by
  unfold stepState normalizeItems
  rw [List.getElem?_map]
  cases b.merge.items[j]? <;> rfl

/-- `PostInv` gives the hypotheses of the insertion simulation. -/
theorem insSafe_of_postInv (hF : PreFacts pre R T D0) (b : ReplayContext) (hI : PostInv pre R T D0 b)
    (hnd : (b.merge.items.map MergeItem.id).Nodup) (e : Event)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e) :
    InsSafe R (stepState G b e).items where
  nd := by unfold stepState normalizeItems; rw [List.map_map]; exact hnd
  pres := fun x hx hR => tomb_count hF b hI e hfut x hx (hF.RT _ hR)
  pred := by
    intro j y hy hR
    have hy' := stepState_getElem (G := G) b e j
    rw [hy] at hy'
    cases hb : b.merge.items[j]? with
    | none => rw [hb] at hy'; cases hy'
    | some yb =>
        rw [hb] at hy'
        simp only [Option.map_some, Option.some.injEq] at hy'
        obtain ⟨p, hj, hp, hpT⟩ := hI.adj j yb hb (hy' ▸ hR)
        have hp' := stepState_getElem (G := G) b e (j - 1)
        rw [hp] at hp'
        cases hq : (stepState G b e).items[j - 1]? with
        | none => rw [hq] at hp'; cases hp'
        | some q =>
            rw [hq] at hp'
            simp only [Option.map_some, Option.some.injEq] at hp'
            exact ⟨q, hj, rfl, tomb_count hF b hI e hfut q (List.mem_of_getElem? hq) (hp' ▸ hpT)⟩
  anch := by
    intro y hy hc0
    have hnot := old_count_pos (G := G) (pre := pre) b e hfut y hy hc0
    obtain ⟨y', hy', hid, hol, hrp, _⟩ := mem_normalize _ _ _ y hy
    rw [hid] at hnot
    obtain ⟨h1, h2⟩ := hI.anch y' hy' hnot
    exact ⟨hol ▸ h1, hrp ▸ h2⟩

theorem not_pre_of_plan (b : ReplayContext) (e : Event) (hI : PostInv pre R T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e) (x : Event)
    (hx : x ∈ eventsToRetreat b.applied b.prepareVersion (parentVersionIds G e) ++
      eventsToAdvance b.applied b.prepareVersion (parentVersionIds G e)) :
    x.id ∉ pre.map Event.id := by
  intro hm
  rcases List.mem_append.mp hx with h | h
  · unfold eventsToRetreat at h
    rw [List.mem_reverse, List.mem_filter, Bool.and_eq_true] at h
    have := h.2.2
    rw [contains_of_mem (hfut _ hm)] at this; cases this
  · unfold eventsToAdvance at h
    rw [List.mem_filter, Bool.and_eq_true] at h
    have := h.2.2
    rw [contains_of_mem (hI.base _ hm)] at this; cases this

theorem newRecord_ok (R : List EventId) (P : MergeItems) (h : InsSafe R P) (idx g : Nat)
    (hgap : prepareGapIndex P idx = some g) (id : EventId) (v : Char) :
    OkOrigin R (newRecord P id v g).originLeft ∧ OkOrigin R (newRecord P id v g).rightParent := by
  have hgcase : g = 0 ∨ ∃ y, P[g - 1]? = some y ∧ y.prepareCount = 1 := by
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    · obtain ⟨y, hy, hvis⟩ := gap_left_visible P idx g hgap hg0
      exact Or.inr ⟨y, hy, by unfold visibleInPrepare at hvis; exact beq_iff_eq.mp hvis⟩
  constructor
  · intro w hw
    simp only [newRecord, insertOrigins] at hw
    split at hw
    · cases hw
    · rename_i hgz
      have hg0 : g ≠ 0 := by intro h0; apply hgz; simp [h0]
      cases hy : P[g - 1]? with
      | none => rw [hy] at hw; cases hw
      | some y =>
          rw [hy] at hw; simp only [Option.map_some, Option.some.injEq] at hw
          obtain ⟨y', hy', hvis⟩ := gap_left_visible P idx g hgap hg0
          rw [hy] at hy'; cases hy'
          have hyc : y.prepareCount = 1 := by unfold visibleInPrepare at hvis; exact beq_iff_eq.mp hvis
          intro hR; have := h.pres y (List.mem_of_getElem? hy) (hw ▸ hR); omega
  · intro w hw
    simp only [newRecord, insertOrigins] at hw
    obtain ⟨y, as, bs, hsplit, has, _, hyid, _⟩ := rightParent_found _ _ _ w hw
    intro hR
    have hyj : P[g + as.length]? = some y := by
      rw [← List.getElem?_drop, hsplit]; simp
    obtain ⟨j0, y0, h1, h2, h3, h4⟩ :=
      h.before_present g hgcase (g + as.length) y (by omega) hyj (hyid ▸ hR)
    have hy0 : y0 ∈ as := by
      have : (P.drop g)[j0 - g]? = some y0 := by
        rw [List.getElem?_drop, show g + (j0 - g) = j0 by omega]; exact h3
      rw [hsplit, List.getElem?_append_left (by omega)] at this
      exact List.mem_of_getElem? this
    exact h4 (has y0 hy0)

theorem ids_at_stepState (b : ReplayContext) (e : Event) (j : Nat) (y : MergeItem)
    (hy : (stepState G b e).items[j]? = some y) : ∃ y', b.merge.items[j]? = some y' ∧ y'.id = y.id := by
  have := stepState_getElem (G := G) b e j
  rw [hy] at this
  cases hb : b.merge.items[j]? with
  | none => rw [hb] at this; cases this
  | some y' => rw [hb] at this; exact ⟨y', rfl, (Option.some.inj this).symm⟩

theorem stepState_at_ids (b : ReplayContext) (e : Event) (j : Nat) (y : MergeItem)
    (hy : b.merge.items[j]? = some y) : ∃ y', (stepState G b e).items[j]? = some y' ∧ y'.id = y.id := by
  have := stepState_getElem (G := G) b e j
  rw [hy] at this
  cases hb : (stepState G b e).items[j]? with
  | none => rw [hb] at this; cases this
  | some y' => rw [hb] at this; exact ⟨y', rfl, Option.some.inj this⟩

/-- **The invariant is preserved by every basic step after the critical prefix.** -/
theorem postInv_step (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre R T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b b' : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b') (hI : PostInv pre R T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id) : PostInv pre R T D0 b' := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hm := walk_step_forward G s (pre ++ mid) rest e b b' hvalid ht hs' hr hstep
  have hb' := walk_step_backward G s (pre ++ mid) rest e b b'.merge hvalid ht hs' hr hm
  rw [hstep] at hb'
  have hpv : b'.prepareVersion = e.id :: parentVersionIds G e := by
    have := congrArg (fun c => c.map ReplayContext.prepareVersion) hb'
    simpa using this
  have hnd : (b.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (pre ++ mid) emptyReplayContext b empty_unique_merge_ids hr
  have hins := insSafe_of_postInv hF b hI hnd e hfut
  have hPmem : ∀ x ∈ (stepState G b e).items, ∃ x' ∈ b.merge.items, x.id = x'.id ∧
      x.originLeft = x'.originLeft ∧ x.rightParent = x'.rightParent := by
    intro x hx
    obtain ⟨x', hx', h1, h2, h3, _⟩ := mem_normalize _ _ _ x hx
    exact ⟨x', hx', h1, h2, h3⟩
  have hbase : ∀ x ∈ pre.map Event.id, x ∈ b'.prepareVersion := by
    intro x hx; rw [hpv]; exact List.mem_cons_of_mem _ (hfut x hx)
  cases hop : e.op with
  | delete j =>
      have hm' : applyNewDeletion (stepState G b e) e.id j = some b'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨it, hit, hit1, hitems, hdels⟩ := applyNewDeletion_shape _ _ e.id j hm'
      have hidsame : ∀ jj : Nat, (b'.merge.items[jj]?).map MergeItem.id = (b.merge.items[jj]?).map MergeItem.id := by
        intro jj
        rw [← stepState_getElem (G := G) b e jj, hitems, List.getElem?_map]
        cases hq : (stepState G b e).items[jj]? with
        | none => rfl
        | some q =>
            simp only [Option.map_some, Option.some.injEq]
            cases hb2 : (q.id == it.id)
            · simp
            · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb2).symm
      refine ⟨?_, ?_, ?_, ?_, hbase⟩
      · intro r hr; rw [hdels]; exact List.mem_cons_of_mem _ (hI.dels0 r hr)
      · intro jj y hy hR
        have h1 := hidsame jj
        rw [hy] at h1
        cases hq : b.merge.items[jj]? with
        | none => rw [hq] at h1; cases h1
        | some q =>
            rw [hq] at h1; simp only [Option.map_some, Option.some.injEq] at h1
            obtain ⟨p, hj, hp, hpT⟩ := hI.adj jj q hq (h1 ▸ hR)
            have h2 := hidsame (jj - 1)
            rw [hp] at h2
            cases hq2 : b'.merge.items[jj - 1]? with
            | none => rw [hq2] at h2; cases h2
            | some p' =>
                rw [hq2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
                exact ⟨p', hj, rfl, h2 ▸ hpT⟩
      · intro x hx hxp
        rw [hitems] at hx
        obtain ⟨x0, hx0, hxe⟩ := List.mem_map.mp hx
        cases hb : (x0.id == it.id)
        · simp only [hb, Bool.false_eq_true, ite_false] at hxe
          subst hxe
          obtain ⟨x', hx', h1, h2, h3⟩ := hPmem _ hx0
          obtain ⟨a1, a2⟩ := hI.anch x' hx' (h1 ▸ hxp)
          exact ⟨h2 ▸ a1, h3 ▸ a2⟩
        · simp only [hb, ite_true] at hxe
          subst hxe
          obtain ⟨x', hx', h1, h2, h3⟩ := hPmem _ hit
          obtain ⟨a1, a2⟩ := hI.anch x' hx' (h1 ▸ hxp)
          exact ⟨h2 ▸ a1, h3 ▸ a2⟩
      · intro r hr hrp
        rw [hdels] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · intro hT
          have := tomb_count hF b hI e hfut it hit hT
          omega
        · exact hI.delT r hr hrp
  | insert i v =>
      have hm' : applyNewInsertion (stepState G b e) e.id i v = some b'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨gap, hgap, hitems, hdels⟩ := applyNewInsertion_record _ _ _ _ _ hm'
      have hgle := (prepareGapIndex_spec _ _ _ hgap).1
      generalize hn : newRecord (stepState G b e).items e.id v gap = n at hitems
      have hd := scanInsertionGap_le (stepState G b e).items n gap hgle
      have hdest := scan_dest (stepState G b e).items n gap
      generalize hdd : scanInsertionGap (stepState G b e).items n gap = d at hitems hd hdest
      have hnid : n.id = e.id := by rw [← hn]; rfl
      refine ⟨?_, ?_, ?_, ?_, hbase⟩
      · intro r hr; rw [hdels]; exact hI.dels0 r hr
      · intro jj y hy hR
        rw [hitems, List.getElem?_insertIdx] at hy
        by_cases hlt : jj < d
        · rw [ite_eq_left hlt] at hy
          obtain ⟨yb, hyb, hybid⟩ := ids_at_stepState (G := G) b e jj y hy
          obtain ⟨p, hj, hp, hpT⟩ := hI.adj jj yb hyb (hybid ▸ hR)
          obtain ⟨p', hp', hp'id⟩ := stepState_at_ids (G := G) b e (jj - 1) p hp
          refine ⟨p', hj, ?_, hp'id ▸ hpT⟩
          rw [hitems, List.getElem?_insertIdx, ite_eq_left (by omega)]; exact hp'
        · rw [ite_eq_right hlt] at hy
          by_cases heq : jj = d
          · rw [ite_eq_left heq, ite_eq_left (by omega)] at hy
            cases hy
            exact absurd (hnid ▸ hR) (fun h => he (hF.Tpre _ (hF.RT _ h)))
          · rw [ite_eq_right heq] at hy
            obtain ⟨yb, hyb, hybid⟩ := ids_at_stepState (G := G) b e (jj - 1) y hy
            obtain ⟨p, hj, hp, hpT⟩ := hI.adj (jj - 1) yb hyb (hybid ▸ hR)
            obtain ⟨p', hp', hp'id⟩ := stepState_at_ids (G := G) b e (jj - 1 - 1) p hp
            by_cases hjd : jj - 1 = d
            · exfalso
              have hc2 := tomb_count hF b hI e hfut p' (List.mem_of_getElem? hp') (hp'id ▸ hpT)
              rcases hdest with h0 | ⟨hd1, o, ho, hoc⟩
              · -- the gap's left neighbour is visible
                have hg0 : gap ≠ 0 := by omega
                obtain ⟨yv, hyv, hvis⟩ := gap_left_visible _ i gap hgap hg0
                rw [show jj - 1 - 1 = gap - 1 by omega, hyv] at hp'
                cases hp'
                unfold visibleInPrepare at hvis; rw [beq_iff_eq] at hvis; omega
              · rw [show jj - 1 - 1 = d - 1 by omega, ho] at hp'
                cases hp'; omega
            · refine ⟨p', by omega, ?_, hp'id ▸ hpT⟩
              rw [hitems, List.getElem?_insertIdx, ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [show jj - 1 - 1 = jj - 1 - 1 by rfl]; exact hp'
      · intro x hx hxp
        rw [hitems, insertIdx_take_drop _ _ _ hd] at hx
        have hx' : x = n ∨ x ∈ (stepState G b e).items := by
          rcases List.mem_append.mp hx with h | h
          · exact Or.inr (List.mem_of_mem_take h)
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_of_mem_drop h)
        rcases hx' with rfl | hxP
        · rw [← hn]; exact newRecord_ok R _ hins i gap hgap e.id v
        · obtain ⟨x', hx'', h1, h2, h3⟩ := hPmem x hxP
          obtain ⟨a1, a2⟩ := hI.anch x' hx'' (h1 ▸ hxp)
          exact ⟨h2 ▸ a1, h3 ▸ a2⟩
      · intro r hr hrp; rw [hdels] at hr; exact hI.delT r hr hrp

theorem mem_tailTombIds (items : MergeItems) (y : EventId) (h : y ∈ tailTombIds items) :
    ∃ j x p, items[j]? = some x ∧ items[j - 1]? = some p ∧ j ≥ 1 ∧ x.effectVisible = false ∧
      p.effectVisible = false ∧ x.id = y := by
  unfold tailTombIds at h
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h
  cases hx : items[j]? with
  | none => rw [hx] at hj; cases hj
  | some x =>
      cases hp : items[j - 1]? with
      | none => rw [hx, hp] at hj; cases hj
      | some p =>
          rw [hx, hp] at hj
          simp only at hj
          split at hj
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
            cases hj
            exact ⟨j, x, p, hx, hp, hc.1.1, hc.1.2, hc.2, rfl⟩
          · cases hj

theorem effect_dropIds (R : List EventId) (items : MergeItems)
    (h : ∀ x ∈ items, x.id ∈ R → x.effectVisible = false) :
    effectTaggedDocument (dropIds R items) = effectTaggedDocument items := by
  unfold effectTaggedDocument dropIds
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  by_cases hR : x.id ∈ R
  · simp [visibleInEffect, h x hx hR]
  · rw [(keep_iff R x).mpr hR]; simp

/-- Every record directly after an old tombstone (`T`) is old (in `pre`). -/
def TombSucc (pre : EventGraph) (T : List EventId) (items : MergeItems) : Prop :=
  ∀ j y p, j ≥ 1 → items[j - 1]? = some p → p.id ∈ T → items[j]? = some y →
    y.id ∈ pre.map Event.id

theorem tombSucc_step (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre R T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b b' : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b') (hI : PostInv pre R T D0 b)
    (hTS : TombSucc pre T b.merge.items)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id) : TombSucc pre T b'.merge.items := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hm := walk_step_forward G s (pre ++ mid) rest e b b' hvalid ht hs' hr hstep
  -- positions of the prepared state carry the ids of `b`
  have hsame : ∀ jj : Nat, ((stepState G b e).items[jj]?).map MergeItem.id =
      (b.merge.items[jj]?).map MergeItem.id := by
    intro jj; rw [← stepState_getElem (G := G) b e jj]
  have back : ∀ (jj : Nat) (y : MergeItem), (stepState G b e).items[jj]? = some y →
      ∃ y' : MergeItem, b.merge.items[jj]? = some y' ∧ y'.id = y.id := fun jj y hy =>
    ids_at_stepState (G := G) b e jj y hy
  cases hop : e.op with
  | delete j =>
      have hm' : applyNewDeletion (stepState G b e) e.id j = some b'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨it, _, _, hitems, _⟩ := applyNewDeletion_shape _ _ e.id j hm'
      have hid : ∀ jj : Nat, (b'.merge.items[jj]?).map MergeItem.id =
          (b.merge.items[jj]?).map MergeItem.id := by
        intro jj
        rw [← hsame jj, hitems, List.getElem?_map]
        cases hq : (stepState G b e).items[jj]? with
        | none => rfl
        | some q =>
            simp only [Option.map_some, Option.some.injEq]
            cases hb2 : (q.id == it.id)
            · simp
            · simp only [ite_true]; exact ((eid_beq_iff _ _).mp hb2).symm
      intro jj y p hj hp hpT hy
      have h1 := hid (jj - 1); rw [hp] at h1
      have h2 := hid jj; rw [hy] at h2
      cases hq1 : b.merge.items[jj - 1]? with
      | none => rw [hq1] at h1; cases h1
      | some p0 =>
          cases hq2 : b.merge.items[jj]? with
          | none => rw [hq2] at h2; cases h2
          | some y0 =>
              rw [hq1] at h1; rw [hq2] at h2
              simp only [Option.map_some, Option.some.injEq] at h1 h2
              rw [h2]; exact hTS jj y0 p0 hj hq1 (h1 ▸ hpT) hq2
  | insert i v =>
      have hm' : applyNewInsertion (stepState G b e) e.id i v = some b'.merge := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
      generalize hn : newRecord (stepState G b e).items e.id v gap = n at hitems
      have hdest := scan_dest (stepState G b e).items n gap
      generalize hdd : scanInsertionGap (stepState G b e).items n gap = d at hitems hdest
      have hnid : n.id = e.id := by rw [← hn]; rfl
      have hnT : n.id ∉ T := fun h => he (hnid ▸ hF.Tpre _ h)
      -- a T record of the prepared state is never directly before the destination
      have hnotT : ∀ q, d ≥ 1 → (stepState G b e).items[d - 1]? = some q → q.id ∉ T := by
        intro q hd1 hq hqT
        have hc2 := tomb_count hF b hI e hfut q (List.mem_of_getElem? hq) hqT
        rcases hdest with h0 | ⟨_, o, ho, hoc⟩
        · have hg0 : gap ≠ 0 := by omega
          obtain ⟨yv, hyv, hvis⟩ := gap_left_visible _ i gap hgap hg0
          rw [show d - 1 = gap - 1 by omega, hyv] at hq
          cases hq
          unfold visibleInPrepare at hvis; rw [beq_iff_eq] at hvis; omega
        · rw [ho] at hq; cases hq; omega
      intro jj y p hj hp hpT hy
      rw [hitems, List.getElem?_insertIdx] at hp hy
      by_cases hlt : jj < d
      · rw [ite_eq_left (by omega : jj - 1 < d)] at hp
        rw [ite_eq_left hlt] at hy
        obtain ⟨p0, hp0, hp0id⟩ := back _ _ hp
        obtain ⟨y0, hy0, hy0id⟩ := back _ _ hy
        rw [← hy0id]; exact hTS jj y0 p0 hj hp0 (hp0id ▸ hpT) hy0
      · rw [ite_eq_right hlt] at hy
        by_cases heq : jj = d
        · -- the new record would follow a T record
          rw [ite_eq_left (by omega : jj - 1 < d)] at hp
          exact absurd hpT (hnotT p (by omega) (heq ▸ hp))
        · rw [ite_eq_right heq] at hy
          by_cases hjd : jj - 1 = d
          · rw [ite_eq_right (by omega), ite_eq_left hjd] at hp
            split at hp
            · cases hp; exact absurd hpT hnT
            · cases hp
          · rw [ite_eq_right (by omega), ite_eq_right hjd] at hp
            obtain ⟨p0, hp0, hp0id⟩ := back _ _ hp
            obtain ⟨y0, hy0, hy0id⟩ := back _ _ hy
            rw [← hy0id]
            exact hTS (jj - 1) y0 p0 (by omega) (by rw [show jj - 1 - 1 = jj - 1 - 1 from rfl]; exact hp0)
              (hp0id ▸ hpT) hy0

theorem critical_setup_gen (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (R : List EventId)
    (hRin : ∀ x ∈ R, ∃ y ∈ c.merge.items, y.id = x ∧ y.effectVisible = false)
    (hRadj : ∀ j y, c.merge.items[j]? = some y → y.id ∈ R →
      ∃ p, j ≥ 1 ∧ c.merge.items[j - 1]? = some p ∧ p.effectVisible = false) :
    PreFacts (sch.take k) R
        ((c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) c.merge.deletions ∧
      PostInv (sch.take k) R
        ((c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) c.merge.deletions c ∧
      (∀ x ∈ c.merge.items, x.id ∈ (sch.take k).map Event.id) ∧
      (∀ f ∈ sch.drop k, f.id ∉ (sch.take k).map Event.id) := by
  have ht := topoOrder_of_schedule G sch hsch
  have hsplit : sch = sch.take k ++ sch.drop k := (List.take_append_drop k sch).symm
  let pre := sch.take k
  let T := (c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id
  obtain ⟨hinv, heff, happ⟩ := walk_prefix_invariants G sch hvalid ht pre [] (sch.drop k)
    emptyReplayContext c (by simp only [List.nil_append, pre]; exact hsplit) rfl
    (walkInvariant_empty G) effectInv_empty hc
  simp only [List.nil_append] at happ
  have hprov : ∀ x ∈ c.merge.items, x.id ∈ pre.map Event.id := by
    intro x hx
    obtain ⟨f, hf, hfid, _⟩ := hinv.pctx.prov x hx
    rw [happ] at hf
    exact List.mem_map.mpr ⟨f, hf, hfid⟩
  have hF : PreFacts pre R T c.merge.deletions := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, hxid, hxv⟩ := hRin y hy
      rw [← hxid]
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hxv]⟩, rfl⟩
    · intro t ht'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
      exact hprov x (List.mem_filter.mp hx).1
    · intro t ht'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨hxm, hxv⟩ := List.mem_filter.mp hx
      have hinvis : x.effectVisible = false := by simpa using hxv
      have : ¬ (∀ r ∈ c.merge.deletions, r.targetId ≠ x.id) := by
        intro h; rw [(heff x hxm).mpr h] at hinvis; cases hinvis
      obtain ⟨r, hr, hrt⟩ : ∃ r ∈ c.merge.deletions, r.targetId = x.id := by
        apply Classical.byContradiction
        intro hno; apply this; intro r hr he; exact hno ⟨r, hr, he⟩
      obtain ⟨d, hd, hdid, _⟩ := hinv.causal r hr
      rw [happ] at hd
      exact ⟨r, hr, hrt, hdid ▸ List.mem_map.mpr ⟨d, hd, rfl⟩⟩
  have hI : PostInv pre R T c.merge.deletions c := by
    refine ⟨fun r hr => hr, ?_, ?_, ?_, hbase⟩
    · intro j y hy hR
      obtain ⟨p, hj, hp, hpv⟩ := hRadj j y hy hR
      exact ⟨p, hj, hp, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_of_getElem? hp,
        by simp [hpv]⟩, rfl⟩⟩
    · intro x hx hxp; exact absurd (hprov x hx) hxp
    · intro r hr hrp
      obtain ⟨d, hd, hdid, _⟩ := hinv.causal r hr
      rw [happ] at hd
      exact absurd (hdid ▸ List.mem_map.mpr ⟨d, hd, rfl⟩) hrp
  have hfresh : ∀ f ∈ sch.drop k, f.id ∉ pre.map Event.id := by
    intro f hf hm
    have hnd' := ht.nodup
    rw [hsplit, List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 f.id hm f.id (List.mem_map.mpr ⟨f, hf, rfl⟩) rfl
  exact ⟨hF, hI, hprov, hfresh⟩

/-- The facts established at a critical prefix for tombstone-run compression:
    `critical_setup_gen` for the removal set `tailTombIds`. -/
theorem critical_setup (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion) :
    PreFacts (sch.take k) (tailTombIds c.merge.items)
        ((c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) c.merge.deletions ∧
      PostInv (sch.take k) (tailTombIds c.merge.items)
        ((c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) c.merge.deletions c ∧
      (∀ x ∈ c.merge.items, x.id ∈ (sch.take k).map Event.id) ∧
      (∀ f ∈ sch.drop k, f.id ∉ (sch.take k).map Event.id) := by
  have hnd : (c.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (sch.take k) emptyReplayContext c empty_unique_merge_ids hc
  apply critical_setup_gen G hvalid sch hsch k c hc hbase
  · -- every compressed record is a tombstone
    intro y hy
    obtain ⟨_, x, _, hx, _, _, hxv, _, hxid⟩ := mem_tailTombIds _ y hy
    exact ⟨x, List.mem_of_getElem? hx, hxid, hxv⟩
  · -- ... directly after a tombstone (IDs are unique, so its position is determined)
    intro j y hy hR
    obtain ⟨j', x, p, hx, hp, hj, _, hpv, hxid⟩ := mem_tailTombIds _ y.id hR
    have hjj : j' = j := by
      have hlt : j' < c.merge.items.length := by
        rcases Nat.lt_or_ge j' c.merge.items.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      have e1 : (c.merge.items.map MergeItem.id)[j']? = some y.id := by
        rw [List.getElem?_map, hx]; simp [hxid]
      have e2 : (c.merge.items.map MergeItem.id)[j]? = some y.id := by
        rw [List.getElem?_map, hy]; rfl
      exact (List.Nodup.getElem?_inj (by simpa using hlt) hnd).mp (e1.trans e2.symm)
    subst hjj
    exact ⟨p, hj, hp, hpv⟩

/-- Old tombstones stay invisible. -/
theorem tomb_invisible (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (ht : TopoOrder G sch) (k : Nat) (b : ReplayContext)
    (hb : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hF : PreFacts pre R T D0) (hI : PostInv pre R T D0 b)
    (y : MergeItem) (hy : y ∈ b.merge.items) (hyT : y.id ∈ T) : y.effectVisible = false := by
  obtain ⟨_, heff, _⟩ := walk_prefix_invariants G sch hvalid ht (sch.take k) [] (sch.drop k)
    emptyReplayContext b (by simp) rfl (walkInvariant_empty G) effectInv_empty hb
  obtain ⟨r, hr, hrt, _⟩ := hF.Tdel _ hyT
  cases hv : y.effectVisible
  · rfl
  · exact absurd hrt ((heff y hy).mp hv r (hI.dels0 r hr))

/-- The prepare version after a critical event, and the future condition. -/
theorem critical_facts (G : EventGraph) (sch : EventGraph) (k : Nat) (e : Event) (b b1 : ReplayContext)
    (he : sch[k]? = some e) (hstep : replayOneEvent G b e = some b1)
    (hcrit : criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true) :
    (∀ x ∈ (sch.take (k + 1)).map Event.id, x ∈ b1.prepareVersion) ∧
    (∀ f ∈ sch.drop (k + 1), ∀ x ∈ (sch.take (k + 1)).map Event.id, x ∈ parentVersionIds G f) := by
  have htake : sch.take (k + 1) = sch.take k ++ [e] := by
    rw [List.take_add_one, he]; rfl
  unfold criticalAfter at hcrit
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hcrit
  obtain ⟨h1, h2⟩ := hcrit
  have hpv : b1.prepareVersion = e.id :: parentVersionIds G e := by
    unfold replayOneEvent at hstep
    cases hp : prepareForEvent b.merge G b.applied b.prepareVersion e with
    | none => rw [hp] at hstep; cases hstep
    | some p =>
        rw [hp] at hstep
        simp only [Option.bind_eq_bind, Option.bind_some] at hstep
        cases hm : applyNewEvent p e with
        | none => rw [hm] at hstep; cases hstep
        | some m =>
            rw [hm] at hstep
            simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hstep
            rw [← hstep]
  constructor
  · intro x hx
    rw [hpv]
    rw [htake] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact mem_of_contains (h1 y hy)
  · intro f hf x hx
    rw [htake] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact mem_of_contains (List.all_eq_true.mp (h2 f hf) y hy)

/-- The old tombstones at the clearing point. -/
def oldTombs (c : ReplayContext) : List EventId :=
  (c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id

/-- The executable test gives the hypotheses of `cleared_document_eq`. -/
theorem critical_hyps (G : EventGraph) (sch : EventGraph) (k : Nat) (e : Event)
    (he : sch[k]? = some e) (hcrit : criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true) :
    (∀ c, (sch.take (k + 1)).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take (k + 1)).map Event.id, x ∈ c.prepareVersion) ∧
    (∀ f ∈ sch.drop (k + 1), ∀ x ∈ (sch.take (k + 1)).map Event.id, x ∈ parentVersionIds G f) := by
  have htake : sch.take (k + 1) = sch.take k ++ [e] := by rw [List.take_add_one, he]; rfl
  constructor
  · intro c hc
    rw [htake, List.foldlM_append] at hc
    cases hc0 : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
    | none => rw [hc0] at hc; cases hc
    | some c0 =>
        rw [hc0] at hc
        simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil] at hc
        cases hstep : replayOneEvent G c0 e with
        | none => rw [hstep] at hc; cases hc
        | some c1 =>
            rw [hstep] at hc
            simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hc
            subst hc
            exact (critical_facts G sch k e c0 c1 he hstep hcrit).1
  · intro f hf x hx
    have hc := hcrit
    unfold criticalAfter at hc
    rw [Bool.and_eq_true, List.all_eq_true] at hc
    rw [htake] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact mem_of_contains (List.all_eq_true.mp (List.all_eq_true.mp hc.2 f hf) y hy)


/-! ## `PostCritical`: the basic replay after a critical version, as one structure

The simulations of the tombstone optimizations all carry the same facts about
the basic context: it is the replay of a schedule prefix, the prefix extends a
critical version at position `k`, and `PreFacts`, `PostInv`, `TombSucc` hold
relative to that critical version. `PostCritical` bundles them, `step`
preserves them, `view` produces the arguments of the one-step lemmas, and
`postCritical_setup` establishes them at the critical version. -/

/-- **The basic context `b` after `i` scheduled events, `k ≤ i` of which
    precede a critical version.** `R ⊆ T` are the records an optimization
    removes and `T` the old tombstones; `D0` is the deletion log at `k`. The
    first four fields do not depend on `i`. -/
structure PostCritical (G sch : EventGraph) (k : Nat) (R T : List EventId)
    (D0 : List RecordedDeletion) (i : Nat) (b : ReplayContext) : Prop where
  valid : StructurallyValid G
  sched : topologicalEvents G = some sch
  facts : PreFacts (sch.take k) R T D0
  /-- every event from position `k` on has the critical prefix in its causal past -/
  fut : ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
    ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e
  le : k ≤ i
  replay : (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b
  inv : PostInv (sch.take k) R T D0 b
  succ : TombSucc (sch.take k) T b.merge.items

/-- The future condition in the form `criticalAfter` and `cleared_document_eq`
    state it (`∀ f ∈ sch.drop k`), as an index condition. -/
theorem fut_of_drop {G sch : EventGraph} {k : Nat}
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f) :
    ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e := by
  intro j hkj e he
  apply hfut
  have : (sch.drop k)[j - k]? = some e := by
    rw [List.getElem?_drop, show k + (j - k) = j by omega]; exact he
  exact List.mem_of_getElem? this

namespace PostCritical

variable {G sch : EventGraph} {k i : Nat} {R T : List EventId} {D0 : List RecordedDeletion}
  {b : ReplayContext}

theorem topo (h : PostCritical G sch k R T D0 i b) : TopoOrder G sch :=
  topoOrder_of_schedule G sch h.sched

/-- **The step at position `i`, in the form the one-step lemmas expect**
    (`sim_step`, `postInv_step`, `gstep`, `fstep`, …): the schedule splits as
    `pre ++ mid ++ e :: rest` with `pre` the critical prefix, `b` is the
    replay of `pre ++ mid`, `e` has `pre` in its causal past and is not in
    `pre`. -/
theorem view (h : PostCritical G sch k R T D0 i b) {e : Event} (he : sch[i]? = some e) :
    sch = sch.take k ++ (sch.take i).drop k ++ e :: sch.drop (i + 1) ∧
    sch.take k ++ (sch.take i).drop k = sch.take i ∧
    (sch.take k ++ (sch.take i).drop k).foldlM (replayOneEvent G) emptyReplayContext = some b ∧
    (∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e) ∧
    e.id ∉ (sch.take k).map Event.id := by
  have hmid : sch.take k ++ (sch.take i).drop k = sch.take i := by
    rw [show sch.take k = (sch.take i).take k by rw [List.take_take, Nat.min_eq_left h.le],
      List.take_append_drop]
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp he
  have hs : sch = sch.take k ++ (sch.take i).drop k ++ sch[i] :: sch.drop (i + 1) := by
    rw [hmid, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  refine ⟨hs, hmid, by rw [hmid]; exact h.replay, h.fut i h.le _ he, ?_⟩
  intro hm
  have hnd := h.topo.nodup
  rw [hs, List.map_append, List.map_append] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ hm) _ (List.mem_cons_self ..) rfl

/-- **One basic step preserves `PostCritical`.** -/
theorem step (h : PostCritical G sch k R T D0 i b) {e : Event} (he : sch[i]? = some e)
    {b' : ReplayContext} (hstep : replayOneEvent G b e = some b') :
    PostCritical G sch k R T D0 (i + 1) b' := by
  obtain ⟨hs, -, hr, hfe, hfr⟩ := h.view he
  exact { h with
    le := Nat.le_succ_of_le h.le
    replay := replay_take_succ he h.replay hstep
    inv := postInv_step h.valid sch h.topo h.facts _ _ e hs b b' hr hstep h.inv hfe hfr
    succ := tombSucc_step h.valid sch h.topo h.facts _ _ e hs b b' hr hstep h.inv h.succ hfe hfr }

/-- Old tombstones are invisible in every post-critical basic context. -/
theorem invisible (h : PostCritical G sch k R T D0 i b) (y : MergeItem) (hy : y ∈ b.merge.items)
    (hyT : y.id ∈ T) : y.effectVisible = false :=
  tomb_invisible G h.valid sch h.topo i b h.replay h.facts h.inv y hy hyT

end PostCritical

/-- **Setup.** At a critical version after `k` scheduled events (`hbase`,
    `hfut`), the basic context is `PostCritical` for its own old tombstones,
    for every removal set `R` of tombstones each directly after a tombstone
    (`R = []` for full clearing, `tailTombIds` for run compression). -/
theorem postCritical_setup {G : EventGraph} (hvalid : StructurallyValid G) {sch : EventGraph}
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e)
    (R : List EventId)
    (hRin : ∀ x ∈ R, ∃ y ∈ c.merge.items, y.id = x ∧ y.effectVisible = false)
    (hRadj : ∀ j y, c.merge.items[j]? = some y → y.id ∈ R →
      ∃ p, j ≥ 1 ∧ c.merge.items[j - 1]? = some p ∧ p.effectVisible = false) :
    PostCritical G sch k R (oldTombs c) c.merge.deletions k c := by
  obtain ⟨hF, hI, hprov, _⟩ := critical_setup_gen G hvalid sch hsch k c hc hbase R hRin hRadj
  exact ⟨hvalid, hsch, hF, hfut, Nat.le_refl k, hc, hI,
    fun _ y _ _ _ _ hy => hprov y (List.mem_of_getElem? hy)⟩

/-- `postCritical_setup` for full clearing (nothing is removed from the basic state). -/
theorem postCritical_setup_nil {G : EventGraph} (hvalid : StructurallyValid G) {sch : EventGraph}
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e) :
    PostCritical G sch k [] (oldTombs c) c.merge.deletions k c :=
  postCritical_setup hvalid hsch k c hc hbase hfut [] (fun _ h => by cases h) (fun _ _ _ h => by cases h)

/-- `postCritical_setup` for tombstone-run compression (`R = tailTombIds`). -/
theorem postCritical_setup_tail {G : EventGraph} (hvalid : StructurallyValid G) {sch : EventGraph}
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e) :
    PostCritical G sch k (tailTombIds c.merge.items) (oldTombs c) c.merge.deletions k c := by
  obtain ⟨hF, hI, hprov, _⟩ := critical_setup G hvalid sch hsch k c hc hbase
  exact ⟨hvalid, hsch, hF, hfut, Nat.le_refl k, hc, hI,
    fun _ y _ _ _ _ hy => hprov y (List.mem_of_getElem? hy)⟩

/-- **`PostCritical` holds along the whole basic continuation.** -/
theorem PostCritical.fold {G sch : EventGraph} {k i : Nat} {R T : List EventId}
    {D0 : List RecordedDeletion} {b b' : ReplayContext} (h : PostCritical G sch k R T D0 i b)
    (hb' : (sch.drop i).foldlM (replayOneEvent G) b = some b') :
    PostCritical G sch k R T D0 (i + (sch.drop i).length) b' :=
  ifold_invariant sch (fun _ => replayOneEvent G) (fun i b => PostCritical G sch k R T D0 i b)
    (fun _ _ _ _ he h hs => h.step he hs) (sch.drop i) i b rfl h b'
    (by rw [ifold_const]; exact hb')


end EgWalker
