import EgWalker.Proofs.Clearing.FullClearing
import EgWalker.Proofs.Correctness

/-!
# Repeated unrestricted full tombstone clearing

`replayRepeatedClearing` replays the schedule with the basic engine and, after
**every** event whose version is critical (`criticalAfter`), drops **every**
tombstone of the current (already cleared) state (`clearTombstones`).
Concurrent insertions and deletions between critical versions are
unrestricted.

* `repeatedClearing_document_eq`: on every structurally valid graph it
  computes exactly the basic replay's visible tagged document, including
  failure (both are `none` together);
* `egWalkerRepeatedClearing_satisfies_strong_list_spec`: it satisfies the
  strong list specification.

## Proof

The simulation invariant `RInv` (after `i` scheduled events) relates the basic
context `b` and the repeatedly cleared context `c` through the
**latest** clearing point `k ≤ i`:

* the basic-only facts after the critical prefix `sch.take k`
  (`PreFacts`, `PostInv`, `TombSucc`), with `T` the tombstones of the basic
  state at `k`;
* `FRel T O b c` with `O` the IDs of `sch.take k`: exactly the one-time
  full-clearing relation of `Proofs/Clearing/FullClearing.lean` (`GRel`, `PairCls`,
  `ShapeFacts`);
* every event from position `k` on has all of `sch.take k` in its causal past.

Between critical versions `RInv` is preserved by the existing one-step
simulation `fstep` (and `fstep_rev` for failure). At a new critical version
`k'` the invariant is **re-established** (`rclear_resetup`) for the new
tombstone set `T'` of the basic state:

* the basic-only facts and `ShapeFacts` come from `clear_setup` at `k'`;
* `PairCls` is vacuous, since every record is old at a critical version;
* the item relation composes: the cleared state is, up to `rightParent`, the
  basic state without `T`; clearing it again removes exactly its invisible
  records, and every record of `T` is invisible in the basic state
  (`tomb_invisible`), so the result is the basic state without its
  tombstones `T'`;
* the deletion logs agree vacuously: no logged deletion is unapplied.

The main insight is that `FRel` only mentions the *basic* state's tombstones,
so the earlier clearings are absorbed: after re-setup the relation is the one
the one-time proof starts from, and nothing about the previous clearing point
must be remembered.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## The total replay function (executable: `EgWalker/Tombstones.lean`) -/

def egWalkerReplayRepeatedClearing (G : EventGraph) : TaggedDocument :=
  ((replayRepeatedClearing G).map (fun s => effectTaggedDocument s.items)).getD []

/-! ## The invariant -/

/-- After `i` scheduled events: the cleared context `c` is related to the basic
    context `b` by the one-time full-clearing relation for the latest clearing
    point `k`. -/
def RInv (G sch : EventGraph) (i : Nat) (b c : ReplayContext) : Prop :=
  ∃ (k : Nat) (T : List EventId) (D0 : List RecordedDeletion), k ≤ i ∧
    PreFacts (sch.take k) [] T D0 ∧ PostInv (sch.take k) [] T D0 b ∧
    TombSucc (sch.take k) T b.merge.items ∧ FRel T ((sch.take k).map Event.id) b c ∧
    (∀ j, k ≤ j → ∀ e, sch[j]? = some e → ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e)

theorem rinv_zero (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) : RInv G sch 0 emptyReplayContext emptyReplayContext := by
  obtain ⟨hPF, hPI, hTS, hrel⟩ := clear_setup G hvalid sch hsch 0 emptyReplayContext rfl
    (fun x hx => by simp at hx)
  exact ⟨0, _, _, Nat.le_refl _, hPF, hPI, hTS, hrel, fun _ _ _ _ x hx => by simp at hx⟩

/-! ## Re-setup at a new critical version -/

theorem eraseRPs_filter_vis (L : MergeItems) :
    eraseRPs (L.filter (·.effectVisible)) = (eraseRPs L).filter (·.effectVisible) := by
  unfold eraseRPs; rw [List.filter_map]; rfl

section
variable {T : List EventId} {D0 : List RecordedDeletion}

/-- **Re-establishing the relation after another clearing.** Let the basic
    context `b` after `k'` scheduled events be at a critical version, and let a
    cleared context `c` be related to it for an earlier clearing point `k`.
    Then clearing `c` again gives a context related to `b` exactly as at a
    one-time clearing point `k'`. -/
theorem rclear_resetup (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k k' : Nat) (hkk : k ≤ k') (b c : ReplayContext)
    (hb : (sch.take k').foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hbase : ∀ x ∈ (sch.take k').map Event.id, x ∈ b.prepareVersion)
    (hF : PreFacts (sch.take k) [] T D0) (hI : PostInv (sch.take k) [] T D0 b)
    (hrel : FRel T ((sch.take k).map Event.id) b c) :
    PreFacts (sch.take k') [] (oldTombs b) b.merge.deletions ∧
      PostInv (sch.take k') [] (oldTombs b) b.merge.deletions b ∧
      TombSucc (sch.take k') (oldTombs b) b.merge.items ∧
      FRel (oldTombs b) ((sch.take k').map Event.id) b (clearCtx c) := by
  have ht := topoOrder_of_schedule G sch hsch
  obtain ⟨hPF', hPI', hTS', ⟨_, _, hE0, hD0⟩, _, hsh'⟩ := clear_setup G hvalid sch hsch k' b hb hbase
  obtain ⟨_, _, hprov, _⟩ := critical_setup_gen G hvalid sch hsch k' b hb hbase []
    (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  obtain ⟨⟨hca, hcpv, hE, hD⟩, _, _⟩ := hrel
  have hOO : ∀ id, id ∈ (sch.take k).map Event.id → id ∈ (sch.take k').map Event.id := by
    intro id hid
    have htk : sch.take k = (sch.take k').take k := by rw [List.take_take, Nat.min_eq_left hkk]
    rw [htk] at hid
    exact ((List.take_sublist _ _).map Event.id).subset hid
  -- every record of `T` is invisible in the basic state
  have hinvis : ∀ y ∈ b.merge.items, y.id ∈ T → y.effectVisible = false := fun y hy hyT =>
    tomb_invisible G hvalid sch ht k' b hb hF hI y hy hyT
  have hfv : (dropIds T b.merge.items).filter (·.effectVisible) = b.merge.items.filter (·.effectVisible) := by
    unfold dropIds
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    cases hv : x.effectVisible
    · simp
    · have : x.id ∉ T := fun h => by rw [hinvis x hx h] at hv; cases hv
      simp [(keep_iff T x).mpr this]
  refine ⟨hPF', hPI', hTS', ⟨hca, hcpv, ?_, ?_⟩, ?_, hsh'⟩
  · -- items: clearing again removes exactly the basic state's tombstones
    show eraseRPs (c.merge.items.filter (·.effectVisible)) = eraseRPs (dropIds (oldTombs b) b.merge.items)
    rw [eraseRPs_filter_vis, hE]
    show ((eraseRPs (dropIds T b.merge.items))).filter (·.effectVisible) = _
    rw [← eraseRPs_filter_vis, hfv]
    exact hE0
  · -- deletion logs: no logged deletion is unapplied
    intro id hid
    have hb0 : recordedDeletionTarget (dropState (oldTombs b) b.merge) id = none := by
      rw [← hD0 id hid]
      show ((b.merge.deletions.filter _).find? _).map _ = none
      cases hf : (b.merge.deletions.find? (fun d => d.deletionId == id)) with
      | none => rw [find?_filter_none _ _ _ hf]; rfl
      | some r =>
          exfalso
          -- the basic log has no entry for an unapplied event
          have hr := List.mem_of_find?_eq_some hf
          have hbq := List.find?_some hf
          have hrid : r.deletionId = id := (eid_beq_iff _ _).mp hbq
          have hsplit : sch = sch.take k' ++ sch.drop k' := (List.take_append_drop k' sch).symm
          obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G sch hvalid ht (sch.take k') [] (sch.drop k')
            emptyReplayContext b (by rw [List.nil_append]; exact hsplit) rfl (walkInvariant_empty G)
            effectInv_empty hb
          simp only [List.nil_append] at happ
          obtain ⟨d, hd, hdid, _⟩ := hinv.pctx.dels r hr
          rw [happ] at hd
          exact hid (hrid ▸ hdid ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
    rw [hb0]
    have hid0 : id ∉ (sch.take k).map Event.id := fun h => hid (hOO id h)
    have hc0 := hD id hid0
    have hbT : recordedDeletionTarget (dropState T b.merge) id = none := by
      have : recordedDeletionTarget (dropState T b.merge) id =
          recordedDeletionTarget (dropState (oldTombs b) b.merge) id := rfl
      rw [this, hb0]
    rw [hbT] at hc0
    show ((c.merge.deletions.filter _).find? _).map _ = none
    cases hf : c.merge.deletions.find? (fun d => d.deletionId == id) with
    | none => rw [find?_filter_none _ _ _ hf]; rfl
    | some r =>
        exfalso
        unfold recordedDeletionTarget at hc0
        rw [hf] at hc0; cases hc0
  · -- right-parent classes: vacuous, every record is old at a critical version
    intro x hx hxO; exact absurd (hprov x hx) hxO

end

/-! ## The simulation -/

/-- **One step of repeated clearing.** If the basic context `b` and the cleared
    context `c` after `i` events satisfy `RInv`, the basic step and the
    repeated-clearing step (basic step, then clearing if the version is
    critical) both fail or both succeed, and `RInv` holds again. Between
    critical versions this is the one-time step `frel_step`; at a new critical
    version the relation is re-established by `rclear_resetup`. -/
theorem rclear_step (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (i : Nat) (e : Event) (he : sch[i]? = some e)
    (b c : ReplayContext) (hb : (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hinv : RInv G sch i b c) :
    Option.Rel (fun b' c' => (sch.take (i + 1)).foldlM (replayOneEvent G) emptyReplayContext = some b' ∧
        RInv G sch (i + 1) b' c')
      (replayOneEvent G b e) (resetStep G sch clearCtx i c e) := by
  obtain ⟨k, T, D0, hki, hF, hI, hTS, hrel, hfut⟩ := hinv
  have H := frel_step (⟨hvalid, hsch, hF, hfut, hki, hb, hI, hTS⟩ : PostCritical G sch k [] T D0 i b)
    he hrel
  unfold resetStep
  cases hx : replayOneEvent G b e with
  | none =>
      rw [hx] at H
      rw [(optRel_none_iff H).mp rfl]; exact .none
  | some b1 =>
      rw [hx] at H
      obtain ⟨c1, hc1, hP1, hrel1⟩ := optRel_some H rfl
      rw [hc1, Option.map_some]
      refine .some ⟨hP1.replay, ?_⟩
      by_cases hcrit : criticalAfter G (sch.take i) e (sch.drop (i + 1)) = true
      · -- a new critical version: clear again and re-establish the relation
        rw [ite_eq_left hcrit]
        obtain ⟨hbase1, hfut1⟩ := critical_facts G sch i e b b1 he hx hcrit
        obtain ⟨hF', hI', hTS', hrel'⟩ := rclear_resetup G hvalid sch hsch k (i + 1) hP1.le b1 c1
          hP1.replay hbase1 hF hP1.inv hrel1
        exact ⟨i + 1, _, _, Nat.le_refl _, hF', hI', hTS', hrel', fut_of_drop hfut1⟩
      · -- the same clearing point, one event further
        rw [ite_eq_right hcrit]
        exact ⟨k, T, D0, hP1.le, hF, hP1.inv, hP1.succ, hrel1, hfut⟩

theorem rclear_sim (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) :
    ∀ (post : EventGraph) (i : Nat) (b c : ReplayContext),
      sch.drop i = post →
      (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b →
      RInv G sch i b c →
      (post.foldlM (replayOneEvent G) b = none → repeatedClearFold G sch i post c = none) ∧
      (∀ b', post.foldlM (replayOneEvent G) b = some b' →
        ∃ c', repeatedClearFold G sch i post c = some c' ∧ RInv G sch (i + post.length) b' c' ∧
          (sch.take (i + post.length)).foldlM (replayOneEvent G) emptyReplayContext = some b') := by
  intro post i b c hd hb hinv
  have H := lockstep sch (fun _ => replayOneEvent G) (resetStep G sch clearCtx)
    (fun i b c => (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b ∧ RInv G sch i b c)
    (fun i e b c he h => rclear_step G hvalid sch hsch i e he b c h.1 h.2) post i b c hd ⟨hb, hinv⟩
  rw [ifold_const, ← repeatedClearFold_eq] at H
  refine ⟨fun h => (optRel_none_iff H).mp h, fun b' h => ?_⟩
  obtain ⟨c', hc', hb', hinv'⟩ := optRel_some H h
  exact ⟨c', hc', hinv', hb'⟩

/-! ## Main theorems -/

/-- **The repeated full-clearing executable computes the basic replay's
    document** on every structurally valid graph, including failure. -/
theorem repeatedClearing_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    (replayRepeatedClearing G).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState G).map (fun s => effectTaggedDocument s.items) := by
  cases hsch : topologicalEvents G with
  | none =>
      have h1 : replayRepeatedClearing G = none := by unfold replayRepeatedClearing; rw [hsch]; rfl
      have h2 : replayEgWalkerState G = none := by unfold replayEgWalkerState; rw [hsch]; rfl
      rw [h1, h2]
  | some sch =>
      have hR : replayRepeatedClearing G =
          (ifold (resetStep G sch clearCtx) 0 sch emptyReplayContext).map (·.merge) := by
        unfold replayRepeatedClearing
        simp only [hsch, Option.bind_eq_bind, Option.bind_some, repeatedClearFold_eq]
        cases ifold (resetStep G sch clearCtx) 0 sch emptyReplayContext <;> rfl
      have H := lockstep sch (fun _ => replayOneEvent G) (resetStep G sch clearCtx)
        (fun i b c => (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b ∧
          RInv G sch i b c)
        (fun i e b c he h => rclear_step G hvalid sch hsch i e he b c h.1 h.2)
        sch 0 emptyReplayContext emptyReplayContext (by simp) ⟨rfl, rinv_zero G hvalid sch hsch⟩
      rw [hR, replayEgWalkerState_ifold hsch, Option.map_map, Option.map_map]
      refine (optRel_map_eq H _ _ ?_).symm
      rintro bF cF ⟨hbF, k, T, D0, hk, hF, hI, hTS, hrel, hfut⟩
      exact frel_document (⟨hvalid, hsch, hF, hfut, hk, hbF, hI, hTS⟩ :
        PostCritical G sch k [] T D0 (0 + sch.length) bF) hrel

/-- **Repeated unrestricted full clearing preserves the document.** On every
    structurally valid graph, if the basic replay succeeds, the replay that
    clears every tombstone at every critical version succeeds with the same
    visible tagged document. Concurrent insertions and deletions are
    unrestricted. -/
theorem repeatedClearing_document_eq_of_some (G : EventGraph) (hvalid : StructurallyValid G)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    ∃ s', replayRepeatedClearing G = some s' ∧ effectTaggedDocument s'.items = effectTaggedDocument s.items := by
  have h := repeatedClearing_document_eq G hvalid
  rw [hs, Option.map_some] at h
  exact Option.map_eq_some_iff.mp h

/-- **Failure agrees too**: if the basic replay fails, so does the repeated
    full-clearing replay. -/
theorem repeatedClearing_none (G : EventGraph) (hvalid : StructurallyValid G)
    (hs : replayEgWalkerState G = none) : replayRepeatedClearing G = none := by
  have h := repeatedClearing_document_eq G hvalid
  rw [hs, Option.map_none] at h
  exact Option.map_eq_none_iff.mp h

/-- **The repeated full-clearing executable satisfies the strong list specification.** -/
theorem egWalkerRepeatedClearing_satisfies_strong_list_spec :
    StrongListSpec egWalkerReplayRepeatedClearing :=
  strongListSpec_of_tagged_eq _ fun G hv => (repeatedClearing_document_eq G hv).symm

/-! ## A multi-clearing, concurrent-insertion example (kernel-checked)

Critical versions after events 1, 2, 3 and 6, so four clearings. After the
clearing at 3 (`b` deleted) replicas 1 and 2 concurrently insert `x` and `y`
after `a`; event 6 merges them and deletes `x`, and the version is critical
again. Replicas 1 and 3 then concurrently insert `p` and `q` after `a`.
Neither continuation is insertion-ordered. In the basic replay `p` and `q`
get the old tombstone `x` as right parent and `y` gets `b`; after the repeated
clearings they get `y` and `none` (far right parents changed at both clearing
points). The state also differs from the one-time clearing
`replayFullClearing`. The documents agree. -/

def multiClearExample : EventGraph :=
  [ { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' },
    { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 1 'b' },
    { id := ⟨1, 2⟩, parents := [⟨1, 1⟩], op := .delete 1 },
    { id := ⟨1, 3⟩, parents := [⟨1, 2⟩], op := .insert 1 'x' },
    { id := ⟨2, 0⟩, parents := [⟨1, 2⟩], op := .insert 1 'y' },
    { id := ⟨1, 4⟩, parents := [⟨1, 3⟩, ⟨2, 0⟩], op := .delete 1 },
    { id := ⟨1, 5⟩, parents := [⟨1, 4⟩], op := .insert 1 'p' },
    { id := ⟨3, 0⟩, parents := [⟨1, 4⟩], op := .insert 1 'q' } ]

/-- The critical positions, and concurrent insertions after both non-trivial clearings. -/
theorem multiClearExample_points :
    (topologicalEvents multiClearExample).map (fun sch =>
      (List.range sch.length).map (criticalAt multiClearExample sch) ==
        [true, true, true, false, false, true, false, false] &&
      !insertOrderedFrom multiClearExample sch 3 && !insertOrderedFrom multiClearExample sch 6) =
      some true := by
  decide

theorem multiClearExample_count : repeatedClearCount multiClearExample = 4 := by decide

theorem multiClearExample_states_differ :
    (replayRepeatedClearing multiClearExample).map (fun s => s.items.map MergeItem.rightParent) ≠
      (replayEgWalkerState multiClearExample).map (fun s => s.items.map MergeItem.rightParent) := by
  decide

theorem multiClearExample_differs_from_single :
    (replayRepeatedClearing multiClearExample).map (fun s => s.items.map MergeItem.rightParent) ≠
      (replayFullClearing multiClearExample).map (fun s => s.items.map MergeItem.rightParent) := by
  decide

theorem multiClearExample_documents_agree :
    (replayRepeatedClearing multiClearExample).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState multiClearExample).map (fun s => effectTaggedDocument s.items) := by
  decide

end EgWalker
