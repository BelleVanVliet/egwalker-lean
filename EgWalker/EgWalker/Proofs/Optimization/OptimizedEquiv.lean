import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Simulation.ReplayFolds

/-!
# The critical-version optimization is equivalent to basic replay

`optimized_replay_eq : replayOptState G = replayEgWalkerState G` holds for
**every** event graph `G`. Consequently the optimized executable satisfies the
strong list specification (`egWalkerOpt_satisfies_strong_list_spec`).

Key invariant (`OptRel`): the merge states are equal; the optimized `recent`
and `version` are the basic `applied` and `prepareVersion` with the
forgotten IDs `base` removed; and `base` is contained in the current prepare
version and in the parent version of every later event. Under these facts the
retreat/advance plans computed over `recent` coincide with the basic plans
(`retreat_plan_eq`, `advance_plan_eq`). Forgotten events are in both the old
and the new version, so neither plan ever selects them.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

theorem retreat_plan_eq (done : EventGraph) (base pv target : List EventId)
    (hbt : ∀ x ∈ base, x ∈ target) :
    eventsToRetreat (done.filter (fun r => !base.contains r.id))
      (pv.filter (fun x => !base.contains x)) (target.filter (fun x => !base.contains x)) =
    eventsToRetreat done pv target := by
  unfold eventsToRetreat
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [contains_filter]
  cases hb : base.contains x.id
  · simp
  · rw [contains_of_mem (hbt _ (mem_of_contains hb))]; simp

theorem advance_plan_eq (done : EventGraph) (base pv target : List EventId)
    (hbp : ∀ x ∈ base, x ∈ pv) :
    eventsToAdvance (done.filter (fun r => !base.contains r.id))
      (pv.filter (fun x => !base.contains x)) (target.filter (fun x => !base.contains x)) =
    eventsToAdvance done pv target := by
  unfold eventsToAdvance
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [contains_filter]
  cases hb : base.contains x.id
  · simp
  · rw [contains_of_mem (hbp _ (mem_of_contains hb))]; simp

theorem check_eq (done : EventGraph) (base target : List EventId)
    (hbd : ∀ x ∈ base, ∃ y ∈ done, y.id = x) :
    (target.filter (fun x => !base.contains x)).all
        (fun id => (done.filter (fun r => !base.contains r.id)).any (fun r => r.id == id)) =
      target.all (fun id => done.any (fun r => r.id == id)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.any_eq_true, List.mem_filter]
  constructor
  · intro h id hid
    cases hb : base.contains id
    · obtain ⟨r, ⟨hr, _⟩, hrid⟩ := h id ⟨hid, by simp [hb]⟩
      exact ⟨r, hr, hrid⟩
    · obtain ⟨y, hy, hyid⟩ := hbd id (mem_of_contains hb)
      exact ⟨y, hy, (eid_beq_iff _ _).mpr hyid⟩
  · intro h id ⟨hid, hnb⟩
    obtain ⟨r, hr, hrid⟩ := h id hid
    have : r.id = id := (eid_beq_iff _ _).mp hrid
    exact ⟨r, ⟨hr, by rw [this]; exact hnb⟩, hrid⟩

/-- The simulation invariant between basic and optimized replay. -/
structure OptRel (G : EventGraph) (b : ReplayContext) (o : OptContext)
    (done rest : EventGraph) : Prop where
  merge : o.merge = b.merge
  applied : b.applied = done
  recent : o.recent = done.filter (fun r => !o.base.contains r.id)
  version : o.version = b.prepareVersion.filter (fun x => !o.base.contains x)
  base_pv : ∀ x ∈ o.base, x ∈ b.prepareVersion
  base_done : ∀ x ∈ o.base, ∃ y ∈ done, y.id = x
  base_future : ∀ f ∈ rest, ∀ x ∈ o.base, x ∈ parentVersionIds G f
  nodup : ((done ++ rest).map Event.id).Nodup

/-- The optimized preparation equals the basic one. -/
theorem opt_prepare_eq (G : EventGraph) (b : ReplayContext) (o : OptContext) (e : Event)
    (done rest : EventGraph) (h : OptRel G b o done (e :: rest)) :
    optPrepare G o e = prepareForEvent b.merge G b.applied b.prepareVersion e := by
  have hbt : ∀ x ∈ o.base, x ∈ parentVersionIds G e := h.base_future e (List.mem_cons_self ..)
  unfold optPrepare optTarget prepareForEvent changePrepareVersion
  rw [h.recent, h.version, h.merge, h.applied, check_eq done o.base _ h.base_done,
    retreat_plan_eq done o.base _ _ hbt, advance_plan_eq done o.base _ _ h.base_pv]

/-- **One step of the history-clearing simulation.** If `OptRel` holds before
    `e`, the basic step and the optimized step (followed by forgetting the
    history if the version after `e` is critical) both fail or both succeed,
    and `OptRel` holds after `e`. -/
theorem opt_step (G : EventGraph) (done rest : EventGraph) (e : Event) (b : ReplayContext)
    (o : OptContext) (h : OptRel G b o done (e :: rest)) :
    Option.Rel (fun b' o' => OptRel G b' o' (done ++ [e]) rest) (replayOneEvent G b e)
      ((optStep G o e).map (fun c' => if criticalAfter G done e rest then clearHistory c' else c')) := by
  have hprep := opt_prepare_eq G b o e done rest h
  have heid : e.id ∉ o.base := by
    intro hm
    obtain ⟨y, hy, hyid⟩ := h.base_done _ hm
    have hnd := h.nodup
    simp only [List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map.mpr ⟨y, hy, rfl⟩) _
      (List.mem_cons_self ..) hyid
  have hstep : optStep G o e = (prepareForEvent b.merge G b.applied b.prepareVersion e).bind
      (fun p => (applyNewEvent p e).bind (fun m => some
        ⟨m, o.recent ++ [e], o.base, e.id :: (parentVersionIds G e).filter (fun x => !o.base.contains x)⟩)) := by
    rw [← hprep]; rfl
  rw [hstep]
  cases hp : prepareForEvent b.merge G b.applied b.prepareVersion e with
  | none =>
      rw [show replayOneEvent G b e = none by simp [replayOneEvent, hp]]; exact .none
  | some p =>
      cases hm : applyNewEvent p e with
      | none =>
          rw [show replayOneEvent G b e = none by simp [replayOneEvent, hp, hm]]
          simp only [Option.bind_some, hm, Option.bind_none, Option.map_none]; exact .none
      | some m =>
          -- the basic check succeeded: the target version is replayed
          have hcheck : (parentVersionIds G e).all
              (fun id => b.applied.any (fun r => r.id == id)) = true := by
            cases hc : (parentVersionIds G e).all (fun id => b.applied.any (fun r => r.id == id))
            · simp [prepareForEvent, hc] at hp
            · rfl
          have htdone : ∀ t ∈ parentVersionIds G e, ∃ y ∈ done, y.id = t := by
            intro t ht
            obtain ⟨y, hy, hyid⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcheck t ht)
            rw [h.applied] at hy
            exact ⟨y, hy, (eid_beq_iff _ _).mp hyid⟩
          have hb' : replayOneEvent G b e = some ⟨m, b.applied ++ [e], e.id :: parentVersionIds G e⟩ := by
            simp [replayOneEvent, hp, hm]
          rw [hb']
          simp only [Option.bind_some, hm, Option.map_some]
          refine .some ?_
          have hnd' : (((done ++ [e]) ++ rest).map Event.id).Nodup := by
            have := h.nodup; simpa using this
          let o1 : OptContext := ⟨m, o.recent ++ [e], o.base, e.id :: (parentVersionIds G e).filter (fun x => !o.base.contains x)⟩
          let b1 : ReplayContext := ⟨m, b.applied ++ [e], e.id :: parentVersionIds G e⟩
          by_cases hc : criticalAfter G done e rest = true
          · show OptRel G b1 (if criticalAfter G done e rest = true then clearHistory o1 else o1) _ _
            rw [ite_eq_left hc]
            unfold criticalAfter at hc
            rw [Bool.and_eq_true] at hc
            obtain ⟨hc1, hc2⟩ := hc
            have hbase : ∀ x, x ∈ (clearHistory o1).base → ∃ y ∈ done ++ [e], y.id = x := by
              intro x hx
              simp only [clearHistory, o1, List.mem_append, List.mem_map] at hx
              rcases hx with hx | ⟨y, hy, rfl⟩
              · obtain ⟨y, hy, hyid⟩ := h.base_done x hx
                exact ⟨y, List.mem_append_left _ hy, hyid⟩
              · rcases hy with hy | hy
                · rw [h.recent] at hy
                  exact ⟨y, List.mem_append_left _ (List.mem_filter.mp hy).1, rfl⟩
                · simp at hy; subst hy; exact ⟨y, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
            have hall : ∀ y ∈ done ++ [e], y.id ∈ (clearHistory o1).base := by
              intro y hy
              simp only [clearHistory, o1, List.mem_append, List.mem_map]
              cases hb : o.base.contains y.id
              · right
                refine ⟨y, ?_, rfl⟩
                rcases List.mem_append.mp hy with hy | hy
                · left; rw [h.recent]; exact List.mem_filter.mpr ⟨hy, by simp [hb]⟩
                · right; exact hy
              · left; exact mem_of_contains hb
            refine ⟨rfl, by simp [b1, h.applied], ?_, ?_, ?_, hbase, ?_, hnd'⟩
            · show [] = _
              symm
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y hy
              have := (List.mem_filter.mp hy).2
              rw [contains_of_mem (hall y (List.mem_filter.mp hy).1)] at this
              cases this
            · show [] = _
              symm
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro t ht
              obtain ⟨ht, hnb⟩ := List.mem_filter.mp ht
              have htb : t ∈ (clearHistory o1).base := by
                rcases List.mem_cons.mp ht with rfl | ht
                · exact hall e (List.mem_append_right _ (List.mem_singleton_self _))
                · obtain ⟨y, hy, rfl⟩ := htdone t ht
                  exact hall y (List.mem_append_left _ hy)
              rw [contains_of_mem htb] at hnb
              cases hnb
            · intro x hx
              obtain ⟨y, hy, rfl⟩ := hbase x hx
              exact mem_of_contains (List.all_eq_true.mp hc1 y hy)
            · intro f hf x hx
              obtain ⟨y, hy, rfl⟩ := hbase x hx
              exact mem_of_contains (List.all_eq_true.mp (List.all_eq_true.mp hc2 f hf) y hy)
          · show OptRel G b1 (if criticalAfter G done e rest = true then clearHistory o1 else o1) _ _
            rw [ite_eq_right hc]
            refine ⟨rfl, by simp [b1, h.applied], ?_, ?_, ?_, ?_, ?_, hnd'⟩
            · show o.recent ++ [e] = _
              rw [h.recent, List.filter_append]
              have : o.base.contains e.id = false := by
                cases hb : o.base.contains e.id
                · rfl
                · exact absurd (mem_of_contains hb) heid
              simp [o1, this]
            · show _ = (e.id :: parentVersionIds G e).filter _
              rw [filter_cons_keep _ _ _ heid]
            · intro x hx
              exact List.mem_cons_of_mem _ (h.base_future e (List.mem_cons_self ..) x hx)
            · intro x hx
              obtain ⟨y, hy, hyid⟩ := h.base_done x hx
              exact ⟨y, List.mem_append_left _ hy, hyid⟩
            · intro f hf x hx
              exact h.base_future f (List.mem_cons_of_mem _ hf) x hx


/-- **The optimized replay computes exactly the basic replay's state**, on every
    event graph (including invalid ones, where both fail). -/
theorem optimized_replay_eq (G : EventGraph) : replayOptState G = replayEgWalkerState G := by
  cases hs : topologicalEvents G with
  | none => unfold replayOptState replayEgWalkerState; rw [hs]; rfl
  | some sch =>
      have hrel : OptRel G emptyReplayContext emptyOptContext (sch.take 0) (sch.drop 0) :=
        ⟨rfl, rfl, rfl, rfl, by intro x hx; simp [emptyOptContext] at hx,
          by intro x hx; simp [emptyOptContext] at hx,
          by intro f _ x hx; simp [emptyOptContext] at hx,
          by simpa using topologicalEvents_unique_ids G sch hs⟩
      have H := lockstep sch (fun _ => replayOneEvent G) (optResetStep G sch)
        (fun i b o => OptRel G b o (sch.take i) (sch.drop i))
        (fun i e b o he h => by
          have hd := drop_eq_cons_of_getElem? he
          have htake : sch.take (i + 1) = sch.take i ++ [e] := by rw [List.take_add_one, he]; rfl
          rw [htake]
          exact opt_step G (sch.take i) (sch.drop (i + 1)) e b o (hd ▸ h))
        sch 0 emptyReplayContext emptyOptContext (by simp) hrel
      have hO : replayOptState G = (ifold (optResetStep G sch) 0 sch emptyOptContext).map (·.merge) := by
        unfold replayOptState
        simp only [hs, Option.bind_eq_bind, Option.bind_some]
        rw [show ([] : EventGraph) = sch.take 0 from rfl, optWalk_eq_ifold G sch sch 0 _ (by simp)]
        cases ifold (optResetStep G sch) 0 sch emptyOptContext <;> rfl
      rw [hO, replayEgWalkerState_ifold hs]
      exact (optRel_map_eq H _ _ (fun _ _ h => h.merge.symm)).symm

theorem optimized_tagged_eq (G : EventGraph) : replayOptTagged G = replayEgWalkerTagged G := by
  unfold replayOptTagged replayEgWalkerTagged; rw [optimized_replay_eq]

theorem optimized_document_eq (G : EventGraph) : replayOpt G = replayEgWalker G := by
  unfold replayOpt replayEgWalker; rw [optimized_replay_eq]

/-- Total optimized replay, as the specification expects. -/
def egWalkerReplayOpt (G : EventGraph) : TaggedDocument := (replayOptTagged G).getD []

theorem egWalkerReplayOpt_eq : egWalkerReplayOpt = egWalkerReplay := by
  funext G
  show (replayOptTagged G).getD [] = (replayEgWalkerTagged G).getD []
  rw [optimized_tagged_eq]

/-- **The optimized executable satisfies the strong list specification.** -/
theorem egWalkerOpt_satisfies_strong_list_spec : StrongListSpec egWalkerReplayOpt := by
  rw [egWalkerReplayOpt_eq]; exact egWalker_satisfies_strong_list_spec

end EgWalker
