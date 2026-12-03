import EgWalker.Proofs.Clearing.ClearingReplay

/-!
# Unrestricted full tombstone clearing

`replayClearedAt G k` replays `k` scheduled events, drops **every** tombstone
(`clearTombstones`), then continues with the basic engine. This module proves
that at a critical version it preserves the document, **without any
restriction on concurrent insertions** (`cleared_document_eq`).

The simulation relation `FRel` between the basic context `b` and the cleared
context `c`:

* `GRel` (from `InsertSequentialClearing.lean`): same history and version, and
  `c`'s records are `b`'s with the old tombstones removed, up to `rightParent`;
* `PairCls`: every new record's two right parents are in the same class: both
  *far* (the right parent determined by the next old record after the origin,
  `farRP`, which clearing may change) or equal and *near* (a new record before
  that old record);
* `ShapeFacts` of the basic state, notably (J): no old record lies strictly
  between a new record's origin and the record.

The scan comparisons then agree (`cls_cmp`, `scan_rel`), although the right
parents differ. This replaces the false static-map condition C1.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- **Full-clearing simulation relation.** `b` is the basic context and `c`
    the cleared one; `T` is the set of tombstones dropped at the clearing
    point and `O` the IDs of the events replayed before it ("old" records).
    `GRel` relates the record lists up to `rightParent`, `PairCls` says the two
    right parents of every new record lie in the same near/far class, and
    `ShapeFacts` records the basic state's order facts, notably (J). -/
def FRel (T O : List EventId) (b c : ReplayContext) : Prop :=
  GRel T O b c ∧ PairCls O b.merge.items c.merge.items ∧ ShapeFacts O T b.merge.items

section
variable {G : EventGraph} {pre : EventGraph} {T : List EventId} {D0 : List RecordedDeletion}

theorem fstep (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b b' c : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b') (hI : PostInv pre [] T D0 b)
    (hTS : TombSucc pre T b.merge.items)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id)
    (hrel : FRel T (pre.map Event.id) b c) :
    ∃ c', replayOneEvent G c e = some c' ∧ FRel T (pre.map Event.id) b' c' := by
  obtain ⟨hprep, ⟨Pc, hPc, hpc, hrelP⟩, hTvis⟩ :=
    cleared_prepare hvalid s ht hF mid rest e hs b c hr hI hfut hrel.1
  obtain ⟨⟨hca, -, hrelM⟩, hpc0, hsh0⟩ := hrel
  -- record keys are unchanged by preparing, on both sides
  have hndb := hsh0.nd
  have hndc : (c.merge.items.map MergeItem.id).Nodup := rel_nodup T _ _ hrelM.1 hndb
  have hkb : (stepState G b e).items.map k3 = b.merge.items.map k3 := normalize_k3 _ _ _
  have hkc : Pc.items.map k3 = c.merge.items.map k3 :=
    changePrepareVersion_k3 _ _ _ _ _ hndc hPc
  have hpcP : PairCls (pre.map Event.id) (stepState G b e).items Pc.items :=
    pairCls_congr _ hkb.symm hkc.symm hpc0
  obtain ⟨p, m, hp, hm, hout⟩ := (replayOneEvent_iff_witness G b b' e).mp hstep
  rw [hprep] at hp; cases hp
  subst hout
  cases hop : e.op with
  | insert pos ch =>
      have hm' : applyNewInsertion (stepState G b e) e.id pos ch = some m := by
        simpa [applyNewEvent, hop] using hm
      have H := cprep_of hvalid s ht hF mid rest e hs b hr hI hTS hsh0 hfut
      obtain ⟨mc, hmc, hdc, hEm, hpcm, hshm⟩ :=
        pair_insert (stepState G b e) Pc m H hrelP.1 hpcP e.id he pos ch hm'
      obtain ⟨_, _, _, hdm⟩ := applyNewInsertion_record _ _ _ _ _ hm'
      refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
        (replayOneEvent_iff_witness G c _ e).mpr ⟨Pc, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
        ⟨by simp [hca], rfl, ?_⟩, hpcm, hshm⟩
      exact lrel_of_items _ Pc (dropState T (stepState G b e)) _ _ hrelP hEm hdc hdm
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
          have hndP : ((stepState G b e).items.map MergeItem.id).Nodup := by
            rw [ids_of_k3 hkb]; exact hndb
          have hndPc : (Pc.items.map MergeItem.id).Nodup := by rw [ids_of_k3 hkc]; exact hndc
          have hkm : m.items.map k3 = (stepState G b e).items.map k3 :=
            applyNewDeletion_k3 _ _ _ _ hndP hm'
          have hkmc : mc.items.map k3 = Pc.items.map k3 := applyNewDeletion_k3 _ _ _ _ hndPc hmc
          refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
            (replayOneEvent_iff_witness G c _ e).mpr ⟨Pc, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
            ⟨by simp [hca], rfl, hcg, ?_⟩, pairCls_congr _ hkm.symm hkmc.symm hpcP,
            shape_congr _ T (idOl_of_k3 (hkm.trans hkb)).symm hsh0⟩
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

/-- **Reverse step**: if the cleared context accepts an event, so does the basic one. -/
theorem fstep_rev (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b c c' : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hI : PostInv pre [] T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id)
    (hrel : FRel T (pre.map Event.id) b c) (hc : replayOneEvent G c e = some c') :
    ∃ b', replayOneEvent G b e = some b' := by
  obtain ⟨hprep, ⟨Pc, -, hpc, hrelP⟩, hTvis⟩ :=
    cleared_prepare hvalid s ht hF mid rest e hs b c hr hI hfut hrel.1
  obtain ⟨p, mc, hp, hmc, _⟩ := (replayOneEvent_iff_witness G c c' e).mp hc
  rw [hpc] at hp; cases hp
  have hgoal : ∀ m, applyNewEvent (stepState G b e) e = some m → ∃ b', replayOneEvent G b e = some b' :=
    fun m hm => ⟨_, (replayOneEvent_iff_witness G b _ e).mpr ⟨_, m, hprep, hm, rfl⟩⟩
  cases hop : e.op with
  | insert pos ch =>
      have hmc' : applyNewInsertion Pc e.id pos ch = some mc := by
        simpa [applyNewEvent, hop] using hmc
      obtain ⟨g, hgap, _, _⟩ := applyNewInsertion_record _ _ _ _ _ hmc'
      have hfrC := fresh_of_apply _ _ _ _ _ hmc'
      have hgapB : (prepareGapIndex (stepState G b e).items pos).isSome = true := by
        have h1 : prepareGapIndex Pc.items pos =
            (prepareGapIndex (stepState G b e).items pos).map (sig T (stepState G b e).items) := by
          rw [← prepareGapIndex_erase, hrelP.1]
          show prepareGapIndex (eraseRPs (dropIds T (stepState G b e).items)) pos = _
          rw [prepareGapIndex_erase, prepareGapIndex_dropIds T _ hTvis pos]
        rw [hgap] at h1
        cases h2 : prepareGapIndex (stepState G b e).items pos with
        | none => rw [h2] at h1; cases h1
        | some _ => rfl
      have hfrB : e.id ∉ (stepState G b e).items.map MergeItem.id := by
        intro hm
        apply hfrC
        rw [rel_ids T _ _ hrelP.1]
        obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hm
        refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, (keep_iff T x).mpr ?_⟩, hxid⟩
        rw [hxid]; exact fun h => he (hF.Tpre _ h)
      obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hgapB
      have hsome : (applyNewInsertion (stepState G b e) e.id pos ch).isSome = true := by
        rw [applyNewInsertion_eq, findMergeItem_fresh _ _ hfrB]; simp [hg0]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      exact hgoal m (by simp [applyNewEvent, hop, hm])
  | delete j =>
      have hmc' : applyNewDeletion Pc e.id j = some mc := by
        simpa [applyNewEvent, hop] using hmc
      have hmD := applyNewDeletion_dropState T (stepState G b e) e.id j hTvis
      have hcg := applyNewDeletion_congr Pc (dropState T (stepState G b e)) hrelP.1 e.id
        (by rw [hrelP.2 e.id he]) j
      rw [hmc', hmD] at hcg
      cases hb : applyNewDeletion (stepState G b e) e.id j with
      | none => rw [hb] at hcg; cases hcg
      | some m =>
          apply hgoal m
          simpa [applyNewEvent, hop] using hb

end

/-! ## Setup at the clearing point -/

/-- At a critical clearing point the basic context and the cleared context are related. -/
theorem clear_setup (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat) (c0 : ReplayContext)
    (hc0 : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c0)
    (hbase0 : ∀ x ∈ (sch.take k).map Event.id, x ∈ c0.prepareVersion) :
    PreFacts (sch.take k) [] (oldTombs c0) c0.merge.deletions ∧
      PostInv (sch.take k) [] (oldTombs c0) c0.merge.deletions c0 ∧
      TombSucc (sch.take k) (oldTombs c0) c0.merge.items ∧
      FRel (oldTombs c0) ((sch.take k).map Event.id) c0 { c0 with merge := clearTombstones c0.merge } := by
  have ht := topoOrder_of_schedule G sch hsch
  obtain ⟨hPF, hPI, hprov, _⟩ := critical_setup_gen G hvalid sch hsch k c0 hc0 hbase0 []
    (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  have hnd : (c0.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (sch.take k) emptyReplayContext c0 empty_unique_merge_ids hc0
  have hK : KeysOK (keysOf c0.merge.items) := by
    have hq := prefix_induction (fun c => KeysOK (keysOf c.merge.items)) G sch
      (by intro k hk; simp [keysOf, emptyReplayContext, emptyMergeState] at hk)
      (keys_step G sch hvalid ht)
    rcases Nat.le_total k sch.length with h | h
    · exact hq k h c0 hc0
    · have hc0' := hc0
      rw [List.take_of_length_le h] at hc0'
      exact hq sch.length (Nat.le_refl _) c0 (by rw [List.take_length]; exact hc0')
  -- at the clearing point every record is old, so the shape facts and the
  -- right-parent classes hold trivially
  have hsh0 : ShapeFacts ((sch.take k).map Event.id) (oldTombs c0) c0.merge.items := by
    refine ⟨hnd, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx _ w hw
      obtain ⟨h1, _⟩ := hK _ ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
      obtain ⟨k', hk', hk'1⟩ := h1 w hw
      obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
      rw [← hk'1]; exact hprov y hy
    · intro x hx hxO; exact absurd (hprov x hx) hxO
    · intro x hx w hw
      obtain ⟨h1, _⟩ := hK _ ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
      obtain ⟨k', hk', hk'1⟩ := h1 w hw
      obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
      rw [← hk'1]; exact List.mem_map_of_mem hy
    · intro j x hj hxO; exact absurd (hprov x (List.mem_of_getElem? hj)) hxO
    · intro j x _ _ hj hxO; exact absurd (hprov x (List.mem_of_getElem? hj)) hxO
  exact ⟨hPF, hPI, fun _ y _ _ _ _ hy => hprov y (List.mem_of_getElem? hy),
    grel_setup G hvalid sch hsch k c0 hc0, fun x hx hxO => absurd (hprov x hx) hxO, hsh0⟩

/-! ## The whole continuation

`fstep` (forward) and `fstep_rev` (backward) together say that one basic step
and one cleared step both fail or both succeed, preserving `FRel`; `lockstep`
extends this to the whole continuation. -/

section
variable {G sch : EventGraph} {k : Nat} {T : List EventId} {D0 : List RecordedDeletion}

/-- **One step of the full-clearing simulation.** -/
theorem frel_step {i : Nat} {b c : ReplayContext} {e : Event}
    (hP : PostCritical G sch k [] T D0 i b) (he : sch[i]? = some e)
    (hrel : FRel T ((sch.take k).map Event.id) b c) :
    Option.Rel (fun b' c' => PostCritical G sch k [] T D0 (i + 1) b' ∧
        FRel T ((sch.take k).map Event.id) b' c')
      (replayOneEvent G b e) (replayOneEvent G c e) := by
  obtain ⟨hs, -, hr, hfe, hfr⟩ := hP.view he
  apply optRel_of_forward_backward
  · intro b' hb'
    obtain ⟨c', hc', hrel'⟩ := fstep hP.valid sch hP.topo hP.facts _ _ e hs b b' c hr hb' hP.inv
      hP.succ hfe hfr hrel
    exact ⟨c', hc', hP.step he hb', hrel'⟩
  · intro c' hc'
    exact fstep_rev hP.valid sch hP.topo hP.facts _ _ e hs b c c' hr hP.inv hfe hfr hrel hc'

/-- **The cleared continuation simulates the basic one**: both fail together,
    or both succeed with `FRel`-related results. -/
theorem cleared_continuation {b c : ReplayContext} (hP : PostCritical G sch k [] T D0 k b)
    (hrel : FRel T ((sch.take k).map Event.id) b c) :
    Option.Rel (fun b' c' => PostCritical G sch k [] T D0 (k + (sch.drop k).length) b' ∧
        FRel T ((sch.take k).map Event.id) b' c')
      ((sch.drop k).foldlM (replayOneEvent G) b) ((sch.drop k).foldlM (replayOneEvent G) c) := by
  rw [foldlM_drop_eq_ifold, foldlM_drop_eq_ifold]
  exact lockstep sch _ _ (fun i b c => PostCritical G sch k [] T D0 i b ∧
      FRel T ((sch.take k).map Event.id) b c)
    (fun i a b c he h => frel_step (i := i) (e := a) (b := b) (c := c) h.1 he h.2) (sch.drop k) k b c rfl ⟨hP, hrel⟩

/-- Related final contexts have the same document. -/
theorem frel_document {i : Nat} {b c : ReplayContext} (hP : PostCritical G sch k [] T D0 i b)
    (hrel : FRel T ((sch.take k).map Event.id) b c) :
    effectTaggedDocument b.merge.items = effectTaggedDocument c.merge.items :=
  (effect_of_cleared T _ _ hrel.1.2.2.1 hP.invisible).symm

end

/-! ## Main theorems -/

/-- Both together: at a critical clearing point the full-clearing replay has
    exactly the basic replay's document, including failure. -/
theorem cleared_document_eq' (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f) :
    (replayClearedAt G k).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState G).map (fun s => effectTaggedDocument s.items) := by
  rw [replayClearedAt_eq hsch]
  apply two_phase_map_eq hsch k clearCtx (fun s => effectTaggedDocument s.items)
  intro c0 hc0
  obtain ⟨-, -, -, hrel0⟩ := clear_setup G hvalid sch hsch k c0 hc0 (hbase c0 hc0)
  exact optRel_mono (fun _ _ h => frel_document h.1 h.2)
    (cleared_continuation (postCritical_setup_nil hvalid hsch k c0 hc0 (hbase c0 hc0)
      (fut_of_drop hfut)) hrel0)

/-- **Unrestricted full tombstone clearing preserves the document.** Let the
    version after the first `k` scheduled events be critical: the prepare
    version then contains all of them (`hbase`), and every later event has all
    of them in its causal past (`hfut`). Then, whenever the basic replay
    succeeds, the full-clearing replay `replayClearedAt G k` succeeds with the
    same visible tagged document. Concurrent insertions and deletions after the
    clearing point are unrestricted. -/
theorem cleared_document_eq (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    ∃ s', replayClearedAt G k = some s' ∧ effectTaggedDocument s'.items = effectTaggedDocument s.items := by
  have h := cleared_document_eq' G hvalid sch hsch k hbase hfut
  rw [hs, Option.map_some] at h
  exact Option.map_eq_some_iff.mp h

/-- **Failure agrees too**: at a critical clearing point, if the basic replay
    fails then so does the full-clearing replay. -/
theorem cleared_none (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f)
    (hs : replayEgWalkerState G = none) : replayClearedAt G k = none := by
  have h := cleared_document_eq' G hvalid sch hsch k hbase hfut
  rw [hs, Option.map_none] at h
  exact Option.map_eq_none_iff.mp h

end EgWalker
