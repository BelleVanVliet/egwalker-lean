import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Tombstone.TombstoneCompressionReplay

/-!
# Online tombstone-run compression

`replayCompressedOnline` replays the schedule and, after **every** event whose
version is critical (`criticalAfter`), compresses tombstone runs in the current
(already compressed) state.

**`online_replay_eq`**: on every structurally valid graph, the result is the
basic replay's final state with some set `R` of records removed, and every
removed record is a tombstone of the basic final state. Hence
**`online_document_eq`**: the documents agree.

Proof:
* the accumulated removal set `R` satisfies the hypotheses of the one-step
  simulation `sim_step` relative to the *latest* critical prefix;
* between critical versions this is preserved by `postInv_step`;
* at a critical version the setup is re-established for `R ++ R₂`
  (`critical_setup_gen`), where `R₂` is the new compression set.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Removal sets compose -/

theorem dropIds_nil (L : MergeItems) : dropIds [] L = L := by
  unfold dropIds; simp

theorem dropCtx_nil (c : ReplayContext) : dropCtx [] c = c := by
  simp [dropCtx, dropState, dropIds_nil]

theorem dropIds_dropIds (R S : List EventId) (L : MergeItems) :
    dropIds S (dropIds R L) = dropIds (R ++ S) L := by
  unfold dropIds
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  have : (R ++ S).contains x.id = (R.contains x.id || S.contains x.id) := by
    simp [List.contains_append]
  rw [this]
  cases R.contains x.id <;> cases S.contains x.id <;> rfl

theorem dropCtx_dropCtx (R S : List EventId) (c : ReplayContext) :
    dropCtx S (dropCtx R c) = dropCtx (R ++ S) c := by
  simp [dropCtx, dropState, dropIds_dropIds]

/-! ## The online invariant -/

/-- After `k` scheduled events: the online context is the basic context `b`
    with the removal set `R` dropped, and `R` is safe relative to the latest
    critical prefix `pre`. -/
def OnlineInv (G sch : EventGraph) (k : Nat) (o b : ReplayContext) : Prop :=
  ∃ (pre mid : EventGraph) (R T : List EventId) (D0 : List RecordedDeletion),
    sch.take k = pre ++ mid ∧ PreFacts pre R T D0 ∧ PostInv pre R T D0 b ∧
    (∀ t ∈ T, ∃ y ∈ b.merge.items, y.id = t) ∧ o = dropCtx R b ∧
    (∀ f ∈ sch.drop k, ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G f) ∧
    (∀ f ∈ sch.drop k, f.id ∉ pre.map Event.id)

theorem onlineInv_zero (G sch : EventGraph) :
    OnlineInv G sch 0 emptyReplayContext emptyReplayContext := by
  refine ⟨[], [], [], [], [], by simp, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, (dropCtx_nil _).symm, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ _ _ h; cases h
  · intro x _ _
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  · intro _ _ _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ _ h; cases h

/-! ## Re-establishing the invariant at a new critical version -/

section
variable {pre : EventGraph} {R T : List EventId} {D0 : List RecordedDeletion}

theorem online_resetup (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k1 : Nat) (b1 : ReplayContext)
    (hb1 : (sch.take k1).foldlM (replayOneEvent G) emptyReplayContext = some b1)
    (hbase : ∀ x ∈ (sch.take k1).map Event.id, x ∈ b1.prepareVersion)
    (hF : PreFacts pre R T D0) (hI : PostInv pre R T D0 b1)
    (hpres : ∀ t ∈ T, ∃ y ∈ b1.merge.items, y.id = t) :
    let R' := R ++ tailTombIds (dropIds R b1.merge.items)
    PreFacts (sch.take k1) R'
        ((b1.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) b1.merge.deletions ∧
      PostInv (sch.take k1) R'
        ((b1.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id) b1.merge.deletions b1 ∧
      (∀ x ∈ b1.merge.items, x.id ∈ (sch.take k1).map Event.id) ∧
      (∀ f ∈ sch.drop k1, f.id ∉ (sch.take k1).map Event.id) := by
  intro R'
  have ht := topoOrder_of_schedule G sch hsch
  let L := b1.merge.items
  have hnd : (L.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (sch.take k1) emptyReplayContext b1 empty_unique_merge_ids hb1
  have hinvisT : ∀ y ∈ L, y.id ∈ T → y.effectVisible = false := fun y hy hyT =>
    tomb_invisible G hvalid sch ht k1 b1 hb1 hF hI y hy hyT
  apply critical_setup_gen G hvalid sch hsch k1 b1 hb1 hbase R'
  · intro x hx
    rcases List.mem_append.mp hx with hR | hR2
    · obtain ⟨y, hy, hyid⟩ := hpres x (hF.RT x hR)
      exact ⟨y, hy, hyid, hinvisT y hy (hyid ▸ hF.RT x hR)⟩
    · obtain ⟨j, x', _, hx', _, _, hxv, _, hxid⟩ := mem_tailTombIds _ x hR2
      exact ⟨x', (List.mem_filter.mp (List.mem_of_getElem? hx')).1, hxid, hxv⟩
  · intro j y hy hyR'
    by_cases hyR : y.id ∈ R
    · obtain ⟨p, hj, hp, hpT⟩ := hI.adj j y hy hyR
      exact ⟨p, hj, hp, hinvisT p (List.mem_of_getElem? hp) hpT⟩
    · have hR2 : y.id ∈ tailTombIds (dropIds R L) := by
        rcases List.mem_append.mp hyR' with h | h
        · exact absurd h hyR
        · exact h
      obtain ⟨j', x', p', hx', hp', hj', _, hpv, hxid⟩ := mem_tailTombIds (dropIds R L) y.id hR2
      have hyD := getElem_dropIds R L j y hy hyR
      have hndD : ((dropIds R L).map MergeItem.id).Nodup :=
        hnd.sublist ((List.filter_sublist (l := L)).map MergeItem.id)
      have hjj : j' = sig R L j := by
        have hlt' : j' < (dropIds R L).length := by
          rcases Nat.lt_or_ge j' (dropIds R L).length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hx'; cases hx'
        have e1 : ((dropIds R L).map MergeItem.id)[j']? = some y.id := by
          rw [List.getElem?_map, hx']; simp [hxid]
        have e2 : ((dropIds R L).map MergeItem.id)[sig R L j]? = some y.id := by
          rw [List.getElem?_map, hyD]; rfl
        exact (List.Nodup.getElem?_inj (by simpa using hlt') hndD).mp (e1.trans e2.symm)
      have hj1 : j ≥ 1 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · exfalso
          have : sig R L 0 = 0 := by simp [sig, dropIds]
          rw [h0] at hjj; omega
        · exact h0
      have hjl : j < L.length := by
        rcases Nat.lt_or_ge j L.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hy; cases hy
      have hq : L[j - 1]? = some L[j - 1] := List.getElem?_eq_getElem (by omega)
      by_cases hqR : L[j - 1].id ∈ R
      · exact ⟨L[j - 1], hj1, hq, hinvisT _ (List.getElem_mem _) (hF.RT _ hqR)⟩
      · have hs := sig_succ_keep R L (j - 1) _ hq hqR
        rw [show j - 1 + 1 = j by omega] at hs
        have hqD := getElem_dropIds R L (j - 1) _ hq hqR
        rw [hjj, hs, show sig R L (j - 1) + 1 - 1 = sig R L (j - 1) by omega, hqD] at hp'
        cases hp'
        exact ⟨_, hj1, hq, hpv⟩

end

/-! ## One step of the simulation -/

/-- **One step of online compression.** If the online context `o` and the basic
    context `b` after `i` events satisfy `OnlineInv`, the basic step and the
    online step (basic step, then compression if the version is critical)
    both fail or both succeed, and `OnlineInv` holds again. Between critical
    versions this is `sim_step` and `postInv_step`; at a critical version the
    invariant is re-established for the enlarged removal set (`online_resetup`). -/
theorem online_step (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (i : Nat) (e : Event) (he : sch[i]? = some e)
    (o b : ReplayContext) (hb : (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hinv : OnlineInv G sch i o b) :
    Option.Rel (fun b' o' => (sch.take (i + 1)).foldlM (replayOneEvent G) emptyReplayContext = some b' ∧
        OnlineInv G sch (i + 1) o' b')
      (replayOneEvent G b e) (resetStep G sch compressCtx i o e) := by
  have ht := topoOrder_of_schedule G sch hsch
  obtain ⟨pre, mid, R, T, D0, htake, hF, hI, hpres, ho, hfut, hfresh⟩ := hinv
  have hd := drop_eq_cons_of_getElem? he
  have hemem : e ∈ sch.drop i := by rw [hd]; exact List.mem_cons_self ..
  have hs : sch = pre ++ mid ++ e :: sch.drop (i + 1) := by
    rw [← htake, ← hd, List.take_append_drop]
  have hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b := by
    rw [← htake]; exact hb
  have htake1 : sch.take (i + 1) = sch.take i ++ [e] := by rw [List.take_add_one, he]; rfl
  unfold resetStep
  rw [ho, sim_step hvalid sch ht hF mid _ e hs b hr hI (hfut e hemem) (hfresh e hemem)]
  cases hstep : replayOneEvent G b e with
  | none => exact .none
  | some b1 =>
      have hb1 := replay_take_succ he hb hstep
      have hI1 := postInv_step hvalid sch ht hF mid _ e hs b b1 hr hstep hI
        (hfut e hemem) (hfresh e hemem)
      have hsub := ids_sublist_step G sch hvalid ht (pre ++ mid) _ e b b1 (by rw [hs]) hr hstep
      have hpres1 : ∀ t ∈ T, ∃ y ∈ b1.merge.items, y.id = t := by
        intro t htT
        obtain ⟨y, hy, hyid⟩ := hpres t htT
        exact List.mem_map.mp (hsub.subset (List.mem_map.mpr ⟨y, hy, hyid⟩))
      refine .some ⟨hb1, ?_⟩
      by_cases hcrit : criticalAfter G (sch.take i) e (sch.drop (i + 1)) = true
      · -- a new critical version: re-establish the invariant for `R ++ R₂`
        simp only [hcrit, ite_true]
        obtain ⟨hbase1, hfut1⟩ := critical_facts G sch i e b b1 he hstep hcrit
        obtain ⟨hF', hI', _, hfresh'⟩ :=
          online_resetup G hvalid sch hsch (i + 1) b1 hb1 hbase1 hF hI1 hpres1
        refine ⟨sch.take (i + 1), [], _, _, _, by simp, hF', hI', ?_, ?_, hfut1, hfresh'⟩
        · intro t ht'
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
          exact ⟨x, (List.mem_filter.mp hx).1, rfl⟩
        · unfold compressCtx; rw [dropCtx_dropCtx]; rfl
      · -- the same critical prefix, one event further
        simp only [hcrit, Bool.false_eq_true, ite_false]
        refine ⟨pre, mid ++ [e], R, T, D0, by rw [htake1, htake, List.append_assoc],
          hF, hI1, hpres1, rfl, ?_, ?_⟩
        · intro f hf; exact hfut f (by rw [hd]; exact List.mem_cons_of_mem _ hf)
        · intro f hf; exact hfresh f (by rw [hd]; exact List.mem_cons_of_mem _ hf)

/-! ## Main theorems -/

/-- **Online tombstone-run compression is correct.** On every structurally valid
    graph, compressing after every critical version yields the basic final state
    with a set `R` of records removed, all of them tombstones. -/
theorem online_replay_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    ∃ R : List EventId, replayCompressedOnline G = (replayEgWalkerState G).map (dropState R) ∧
      ∀ s, replayEgWalkerState G = some s → ∀ x ∈ s.items, x.id ∈ R → x.effectVisible = false := by
  cases hsch : topologicalEvents G with
  | none =>
      have h1 : replayCompressedOnline G = none := by unfold replayCompressedOnline; rw [hsch]; rfl
      have h2 : replayEgWalkerState G = none := by unfold replayEgWalkerState; rw [hsch]; rfl
      exact ⟨[], by rw [h1, h2]; rfl, fun _ h => by rw [h2] at h; cases h⟩
  | some sch =>
      have ht := topoOrder_of_schedule G sch hsch
      have hO : replayCompressedOnline G =
          (ifold (resetStep G sch compressCtx) 0 sch emptyReplayContext).map (·.merge) := by
        unfold replayCompressedOnline
        simp only [hsch, Option.bind_eq_bind, Option.bind_some, onlineFold_eq]
        cases ifold (resetStep G sch compressCtx) 0 sch emptyReplayContext <;> rfl
      have hrel := lockstep sch (fun _ => replayOneEvent G) (resetStep G sch compressCtx)
        (fun i b o => (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b ∧
          OnlineInv G sch i o b)
        (fun i e b o he h => online_step G hvalid sch hsch i e he o b h.1 h.2)
        sch 0 emptyReplayContext emptyReplayContext (by simp) ⟨rfl, onlineInv_zero G sch⟩
      rw [hO, replayEgWalkerState_ifold hsch]
      generalize ifold (fun _ => replayOneEvent G) 0 sch emptyReplayContext = x at hrel ⊢
      generalize ifold (resetStep G sch compressCtx) 0 sch emptyReplayContext = y at hrel ⊢
      cases hrel with
      | none => exact ⟨[], rfl, fun _ h => by cases h⟩
      | some h =>
          obtain ⟨hb', pre, mid, R, T, D0, _, hF, hI, _, hoeq, _, _⟩ := h
          refine ⟨R, by rw [hoeq]; rfl, ?_⟩
          intro s hs x hx hxR
          cases hs
          exact tomb_invisible G hvalid sch ht _ _ hb' hF hI x hx (hF.RT _ hxR)

/-- **Online tombstone-run compression preserves the document.** -/
theorem online_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    (replayCompressedOnline G).map (fun s => effectTaggedDocument s.items) = replayEgWalkerTagged G := by
  obtain ⟨R, heq, hinv⟩ := online_replay_eq G hvalid
  rw [heq]
  unfold replayEgWalkerTagged
  cases hs : replayEgWalkerState G with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.some.injEq, dropState]
      exact effect_dropIds R s.items (hinv s hs)

/-! ## The strong list specification for online compression -/

def egWalkerReplayOnline (G : EventGraph) : TaggedDocument :=
  ((replayCompressedOnline G).map (fun s => effectTaggedDocument s.items)).getD []

theorem egWalkerOnline_satisfies_strong_list_spec : StrongListSpec egWalkerReplayOnline :=
  strongListSpec_of_tagged_eq _ fun G hv => (online_document_eq G hv).symm

end EgWalker
