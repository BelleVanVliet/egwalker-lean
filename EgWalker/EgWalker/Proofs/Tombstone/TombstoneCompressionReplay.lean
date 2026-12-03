import EgWalker.Proofs.Tombstone.PostCritical

/-!
# Tombstone-run compression: the replay simulation

Fix a topological order `pre ++ post` such that, after `pre`, the prepare
version contains all of `pre`, and every event of `post` has all of `pre` in
its causal past (a critical version). Let

* `T` be the IDs of the effect-invisible records after `pre` (old tombstones);
* `R ⊆ T` be the IDs of old tombstones whose predecessor is also an old
  tombstone (`tailTombIds`).

`PostInv` is an invariant of the basic replay of `post`. `sim_step` shows that,
under `PostInv`, one basic step commutes with removing `R`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## One step of the simulation -/

section
variable {G : EventGraph} {pre : EventGraph} {R T : List EventId} {D0 : List RecordedDeletion}

/-- **One basic step commutes with removing `R`.** -/
theorem sim_step (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre R T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hI : PostInv pre R T D0 b)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e)
    (he : e.id ∉ pre.map Event.id) :
    replayOneEvent G (dropCtx R b) e = (replayOneEvent G b e).map (dropCtx R) := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hprep := walk_prepare_exists G s (pre ++ mid) rest e b hvalid ht hs' hr
  have hnd : (b.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (pre ++ mid) emptyReplayContext b empty_unique_merge_ids hr
  have hRpre : ∀ x, x ∈ R → x ∈ pre.map Event.id := fun x hx => hF.Tpre x (hF.RT x hx)
  -- planned events never touch removed records
  have hsafe : ∀ x ∈ eventsToRetreat b.applied b.prepareVersion (parentVersionIds G e) ++
      eventsToAdvance b.applied b.prepareVersion (parentVersionIds G e), SafeFor R b.merge.deletions x := by
    intro x hx
    have hxp := not_pre_of_plan b e hI hfut x hx
    refine ⟨fun _ _ _ hR => hxp (hRpre _ hR), ?_⟩
    intro t ht hR
    cases hf : b.merge.deletions.find? (fun d => d.deletionId == x.id) with
    | none => rw [hf] at ht; cases ht
    | some r =>
        rw [hf] at ht; simp only [Option.map_some, Option.some.injEq] at ht
        have hr' := List.mem_of_find?_eq_some hf
        have hb := List.find?_some hf
        have hrid : r.deletionId = x.id := (eid_beq_iff _ _).mp hb
        exact hI.delT r hr' (by rw [hrid]; exact hxp) (ht ▸ hF.RT _ hR)
  have hprepC : prepareForEvent (dropState R b.merge) G b.applied b.prepareVersion e =
      some (dropState R (stepState G b e)) := by
    have : prepareForEvent (dropState R b.merge) G b.applied b.prepareVersion e =
        (prepareForEvent b.merge G b.applied b.prepareVersion e).map (dropState R) := by
      unfold prepareForEvent
      simp only
      by_cases hc : ((parentVersionIds G e).all fun id => b.applied.any fun e => e.id == id) = true
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact changePrepareVersion_dropState R b.merge b.applied _ _ hsafe
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
    rw [this, hprep]; rfl
  have hins := insSafe_of_postInv hF b hI hnd e hfut
  have happly : applyNewEvent (dropState R (stepState G b e)) e =
      (applyNewEvent (stepState G b e) e).map (dropState R) := by
    unfold applyNewEvent
    cases hop : e.op with
    | insert i v =>
        exact applyNewInsertion_dropState R _ e.id i v (fun h => he (hRpre _ h)) hins
    | delete j =>
        exact applyNewDeletion_dropState R _ e.id j hins.invis
  unfold replayOneEvent
  simp only [dropCtx]
  rw [hprepC, hprep]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [happly]
  cases applyNewEvent (stepState G b e) e <;> rfl

end

/-- `sim_step` for a post-critical basic context. -/
theorem PostCritical.sim {G sch : EventGraph} {k i : Nat} {R T : List EventId}
    {D0 : List RecordedDeletion} {b : ReplayContext} (h : PostCritical G sch k R T D0 i b)
    {e : Event} (he : sch[i]? = some e) :
    replayOneEvent G (dropCtx R b) e = (replayOneEvent G b e).map (dropCtx R) := by
  obtain ⟨hs, -, hr, hfe, hfr⟩ := h.view he
  exact sim_step h.valid sch h.topo h.facts _ _ e hs b hr h.inv hfe hfr

/-! ## The whole replay

The simulation invariant is "the compressed context is the basic context with
`R` removed", together with `PostCritical` for the basic context. `sim_step`
gives one step of `lockstep`. -/

/-- The compressed continuation is the basic continuation with `R` removed;
    both fail together. -/
theorem compressed_continuation {G sch : EventGraph} {k : Nat} {R T : List EventId}
    {D0 : List RecordedDeletion} {c : ReplayContext} (h : PostCritical G sch k R T D0 k c) :
    Option.Rel (fun b c' => PostCritical G sch k R T D0 (k + (sch.drop k).length) b ∧ c' = dropCtx R b)
      ((sch.drop k).foldlM (replayOneEvent G) c)
      ((sch.drop k).foldlM (replayOneEvent G) (dropCtx R c)) := by
  rw [foldlM_drop_eq_ifold, foldlM_drop_eq_ifold]
  refine lockstep sch _ _ (fun i b c' => PostCritical G sch k R T D0 i b ∧ c' = dropCtx R b)
    ?_ (sch.drop k) k c _ rfl ⟨h, rfl⟩
  rintro i e b _ he ⟨hP, rfl⟩
  rw [hP.sim he]
  cases hb : replayOneEvent G b e with
  | none => exact .none
  | some b' => exact .some ⟨hP.step he hb, rfl⟩

/-- **Tombstone-run compression is correct.** At a critical version (`hbase`, `hfut`),
    replaying with compressed tombstone runs yields the basic replay's final
    state with the compressed records removed. In particular the documents
    agree (`compressed_document_eq`). -/
theorem compressed_replay_eq (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f) :
    ∃ R : List EventId, replayCompressedAt G k = (replayEgWalkerState G).map (dropState R) ∧
      ∀ s, replayEgWalkerState G = some s → ∀ x ∈ s.items, x.id ∈ R → x.effectVisible = false := by
  rw [replayCompressedAt_eq hsch, replayEgWalkerState_split hsch k]
  cases hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => exact ⟨[], rfl, fun _ h => by cases h⟩
  | some c =>
      have hP := postCritical_setup_tail hvalid hsch k c hc (hbase c hc) (fut_of_drop hfut)
      have hrel := compressed_continuation hP
      refine ⟨tailTombIds c.merge.items, ?_, ?_⟩
      · simp only [Option.bind_some, Option.map_map]
        exact optRel_map_eq hrel _ _ (fun b c' h => by rw [h.2]; rfl) |>.symm
      · -- compressed records were tombstones at the critical version and stay invisible
        intro s hs x hx hxR
        simp only [Option.bind_some] at hs
        obtain ⟨bF, hbF, rfl⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨_, -, hPF, -⟩ := optRel_some hrel hbF
        exact hPF.invisible x hx (hP.facts.RT _ hxR)

/-- **Tombstone-run compression preserves the document.** -/
theorem compressed_document_eq (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f) :
    (replayCompressedAt G k).map (fun s => effectTaggedDocument s.items) = replayEgWalkerTagged G := by
  obtain ⟨R, heq, hinv⟩ := compressed_replay_eq G hvalid sch hsch k hbase hfut
  rw [heq]
  unfold replayEgWalkerTagged
  cases hs : replayEgWalkerState G with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.some.injEq, dropState]
      exact effect_dropIds R s.items (hinv s hs)

/-- **Tombstone-run compression at a detected critical version.** If the
    executable check `criticalAfter` holds after the `k`-th scheduled event,
    compression there preserves the document. -/
theorem compressed_document_eq_of_critical (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat) (e : Event)
    (he : sch[k]? = some e)
    (hcrit : criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true) :
    (replayCompressedAt G (k + 1)).map (fun s => effectTaggedDocument s.items) =
      replayEgWalkerTagged G :=
  have ⟨hbase, hfut⟩ := critical_hyps G sch k e he hcrit
  compressed_document_eq G hvalid sch hsch (k + 1) hbase hfut

/-! ## No new record directly follows an old tombstone

Toward full tombstone clearing: after a critical version, the record directly
after an old tombstone is always an old record. So clearing an old tombstone
never separates a new record from its list predecessor. -/

/-- **No new record directly follows an old tombstone.** At a critical version
    (`hbase`, `hfut`), let `T` be the tombstones of the state after the first `k`
    scheduled events. Then in the final basic replay state, every record
    directly after a member of `T` is one of those first `k` events. -/
theorem tomb_successor_old (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k : Nat) (c : ReplayContext)
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    (hbase : ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hfut : ∀ f ∈ sch.drop k, ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G f)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    TombSucc (sch.take k) ((c.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id)
      s.items := by
  obtain ⟨bF, hbF, rfl⟩ := replayEgWalkerState_some_split hsch k hc hs
  exact ((postCritical_setup_nil hvalid hsch k c hc hbase (fut_of_drop hfut)).fold hbF).succ

end EgWalker
