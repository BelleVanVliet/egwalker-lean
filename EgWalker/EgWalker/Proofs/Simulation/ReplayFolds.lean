import EgWalker.FastReplay
import EgWalker.Proofs.Simulation.Lockstep
import EgWalker.Tombstones

/-!
# The replays as folds

Every executable replay in this development is a fold of a partial step over
the topological schedule. This module states that once, for each executable,
in the form the simulation theorems of `Simulation/Lockstep.lean` use:

* the basic replay `replayEgWalkerState` is the fold of `replayOneEvent`,
  and can be split at any schedule position (`replayEgWalkerState_split`);
* the **two-phase** replays `replayClearedAt` and `replayCompressedAt` run the
  basic fold, edit the context once (`clearCtx`, `compressCtx`), and continue
  with the basic fold; `two_phase_map_eq` / `two_phase_forward` reduce their
  correctness to a statement about the two continuations;
* the **reset** replays `onlineFold` and `repeatedClearFold` are the same
  algorithm, a position-indexed fold of `resetStep` (basic step, then an edit
  after every critical version), with different edits;
* the memoized replay `fastFold` is a fold of `replayOneEventWith`.

Only executable definitions are used; no invariant of the replay.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## The basic replay -/

/-- The replay of the next prefix. -/
theorem replay_take_succ {G sch : EventGraph} {i : Nat} {e : Event} {b b' : ReplayContext}
    (he : sch[i]? = some e)
    (hb : (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b') :
    (sch.take (i + 1)).foldlM (replayOneEvent G) emptyReplayContext = some b' := by
  rw [List.take_add_one, he, Option.toList_some, List.foldlM_append, hb]
  simp [hstep]

/-- The basic replay, split at schedule position `k`. -/
theorem replayEgWalkerState_split {G sch : EventGraph} (hsch : topologicalEvents G = some sch)
    (k : Nat) :
    replayEgWalkerState G = ((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
      (fun c => ((sch.drop k).foldlM (replayOneEvent G) c).map (·.merge)) := by
  have hfold : sch.foldlM (replayOneEvent G) emptyReplayContext =
      ((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
        (fun c => (sch.drop k).foldlM (replayOneEvent G) c) := by
    conv => lhs; rw [← List.take_append_drop k sch]
    rw [List.foldlM_append]; rfl
  unfold replayEgWalkerState
  simp only [hsch, Option.bind_eq_bind, Option.bind_some]
  show (sch.foldlM (replayOneEvent G) emptyReplayContext).bind _ = _
  rw [hfold]
  cases (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => rfl
  | some c =>
      simp only [Option.bind_some]
      cases (sch.drop k).foldlM (replayOneEvent G) c <;> rfl

/-- A successful basic replay passes through every context reached by its prefix. -/
theorem replayEgWalkerState_some_split {G sch : EventGraph} (hsch : topologicalEvents G = some sch)
    (k : Nat) {c : ReplayContext}
    (hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c)
    {s : MergeState} (hs : replayEgWalkerState G = some s) :
    ∃ bF, (sch.drop k).foldlM (replayOneEvent G) c = some bF ∧ s = bF.merge := by
  rw [replayEgWalkerState_split hsch k, hc, Option.bind_some] at hs
  obtain ⟨bF, hbF, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨bF, hbF, rfl⟩

/-! ## Two-phase replays -/

/-- **Two-phase replays agree with the basic replay** (up to `D`) whenever,
    at every context reached after the prefix, the basic continuation and the
    continuation from the edited context `f c` both fail or both succeed with
    results with the same `D`. -/
theorem two_phase_map_eq {δ : Type} {G sch : EventGraph} (hsch : topologicalEvents G = some sch)
    (k : Nat) (f : ReplayContext → ReplayContext) (D : MergeState → δ)
    (h : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      Option.Rel (fun b c => D b.merge = D c.merge) ((sch.drop k).foldlM (replayOneEvent G) c)
        ((sch.drop k).foldlM (replayOneEvent G) (f c))) :
    (((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
        (fun c => ((sch.drop k).foldlM (replayOneEvent G) (f c)).map (·.merge))).map D =
      (replayEgWalkerState G).map D := by
  rw [replayEgWalkerState_split hsch k]
  cases hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => rfl
  | some c =>
      simp only [Option.bind_some, Option.map_map]
      exact (optRel_map_eq (h c hc) _ _ (fun _ _ hbc => hbc)).symm

/-- The forward version of `two_phase_map_eq`: every successful basic replay is
    matched by the two-phase replay with the same `D`. -/
theorem two_phase_forward {δ : Type} {G sch : EventGraph} (hsch : topologicalEvents G = some sch)
    (k : Nat) (f : ReplayContext → ReplayContext) (D : MergeState → δ)
    (h : ∀ c b', (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      (sch.drop k).foldlM (replayOneEvent G) c = some b' →
      ∃ c', (sch.drop k).foldlM (replayOneEvent G) (f c) = some c' ∧ D b'.merge = D c'.merge)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    ∃ s', ((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
        (fun c => ((sch.drop k).foldlM (replayOneEvent G) (f c)).map (·.merge)) = some s' ∧
      D s' = D s := by
  rw [replayEgWalkerState_split hsch k] at hs
  cases hc : (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => rw [hc] at hs; cases hs
  | some c =>
      rw [hc, Option.bind_some] at hs
      cases hb : (sch.drop k).foldlM (replayOneEvent G) c with
      | none => rw [hb] at hs; cases hs
      | some b' =>
          rw [hb] at hs; cases hs
          obtain ⟨c', hc', hD⟩ := h c b' hc hb
          exact ⟨c'.merge, by rw [Option.bind_some, hc']; rfl, hD.symm⟩

/-- `replayClearedAt` is a two-phase replay with edit `clearCtx`. -/
theorem replayClearedAt_eq {G sch : EventGraph} (hsch : topologicalEvents G = some sch) (k : Nat) :
    replayClearedAt G k = ((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
      (fun c => ((sch.drop k).foldlM (replayOneEvent G) (clearCtx c)).map (·.merge)) := by
  unfold replayClearedAt
  simp only [hsch, Option.bind_eq_bind, Option.bind_some]
  cases (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => rfl
  | some c =>
      simp only [Option.bind_some]
      show ((sch.drop k).foldlM (replayOneEvent G) (clearCtx c)).bind (fun f => some f.merge) = _
      cases (sch.drop k).foldlM (replayOneEvent G) (clearCtx c) <;> rfl

/-- `replayCompressedAt` is a two-phase replay with edit `compressCtx`. -/
theorem replayCompressedAt_eq {G sch : EventGraph} (hsch : topologicalEvents G = some sch) (k : Nat) :
    replayCompressedAt G k = ((sch.take k).foldlM (replayOneEvent G) emptyReplayContext).bind
      (fun c => ((sch.drop k).foldlM (replayOneEvent G) (compressCtx c)).map (·.merge)) := by
  unfold replayCompressedAt
  simp only [hsch, Option.bind_eq_bind, Option.bind_some]
  cases (sch.take k).foldlM (replayOneEvent G) emptyReplayContext with
  | none => rfl
  | some c =>
      simp only [Option.bind_some]
      show ((sch.drop k).foldlM (replayOneEvent G) (compressCtx c)).bind (fun f => some f.merge) = _
      cases (sch.drop k).foldlM (replayOneEvent G) (compressCtx c) <;> rfl

/-- The basic continuation and its simulation, as position-indexed folds
    (`lockstep` / `forward` are stated for `ifold`). -/
theorem foldlM_drop_eq_ifold (G sch : EventGraph) (k : Nat) (c : ReplayContext) :
    (sch.drop k).foldlM (replayOneEvent G) c =
      ifold (fun _ => replayOneEvent G) k (sch.drop k) c :=
  (ifold_const _ k _ c).symm

/-! ## Replays that edit the context after every critical version -/

/-- One step of a replay that applies `f` after every critical version. -/
def resetStep (G sch : EventGraph) (f : ReplayContext → ReplayContext) (i : Nat)
    (c : ReplayContext) (e : Event) : Option ReplayContext :=
  (replayOneEvent G c e).map
    (fun c' => if criticalAfter G (sch.take i) e (sch.drop (i + 1)) then f c' else c')

theorem onlineFold_eq (G sch : EventGraph) :
    ∀ (i : Nat) (post : EventGraph) (c : ReplayContext),
      onlineFold G sch i post c = ifold (resetStep G sch compressCtx) i post c
  | _, [], _ => rfl
  | i, e :: rest, c => by
      rw [ifold_cons]
      unfold onlineFold resetStep
      cases replayOneEvent G c e with
      | none => rfl
      | some c' => exact onlineFold_eq G sch (i + 1) rest _

theorem repeatedClearFold_eq (G sch : EventGraph) :
    ∀ (i : Nat) (post : EventGraph) (c : ReplayContext),
      repeatedClearFold G sch i post c = ifold (resetStep G sch clearCtx) i post c
  | _, [], _ => rfl
  | i, e :: rest, c => by
      rw [ifold_cons]
      unfold repeatedClearFold resetStep
      cases replayOneEvent G c e with
      | none => rfl
      | some c' => exact repeatedClearFold_eq G sch (i + 1) rest _

/-- The basic replay of a whole schedule, as a position-indexed fold. -/
theorem replayEgWalkerState_ifold {G sch : EventGraph} (hsch : topologicalEvents G = some sch) :
    replayEgWalkerState G =
      (ifold (fun _ => replayOneEvent G) 0 sch emptyReplayContext).map (·.merge) := by
  rw [replayEgWalkerState_split hsch 0, ifold_const]
  simp only [List.take_zero, List.foldlM_nil, List.drop_zero]
  rfl

/-! ## The memoized replay -/

/-- `fastFold` is a position-indexed fold (`ifold`) of the memoized step. -/
theorem fastFold_eq_ifold (table : List (EventId × List EventId)) :
    ∀ (i : Nat) (L : EventGraph) (c : ReplayContext),
      fastFold table L c =
        ifold (fun _ c e => replayOneEventWith ((table.lookup e.id).getD []) c e) i L c
  | _, [], _ => rfl
  | i, e :: rest, c => by
      rw [ifold_cons]
      simp only [fastFold, Option.bind_eq_bind]
      cases replayOneEventWith ((table.lookup e.id).getD []) c e with
      | none => rfl
      | some c' => exact fastFold_eq_ifold table (i + 1) rest c'

/-! ## History clearing -/

/-- One step of the history-clearing replay at schedule position `i`. -/
def optResetStep (G sch : EventGraph) (i : Nat) (o : OptContext) (e : Event) : Option OptContext :=
  (optStep G o e).map
    (fun c' => if criticalAfter G (sch.take i) e (sch.drop (i + 1)) then clearHistory c' else c')

/-- `optWalk` along the schedule is a position-indexed fold of `optResetStep`. -/
theorem optWalk_eq_ifold (G sch : EventGraph) :
    ∀ (post : EventGraph) (i : Nat) (o : OptContext), sch.drop i = post →
      optWalk G (sch.take i) post o = ifold (optResetStep G sch) i post o
  | [], _, _, _ => rfl
  | e :: rest, i, o, hd => by
      obtain ⟨he, hd'⟩ := drop_eq_cons hd
      subst hd'
      have htake : sch.take (i + 1) = sch.take i ++ [e] := by rw [List.take_add_one, he]; rfl
      rw [ifold_cons, show optResetStep G sch i o e = (optStep G o e).map (fun c' =>
        if criticalAfter G (sch.take i) e (sch.drop (i + 1)) then clearHistory c' else c') from rfl]
      conv => lhs; unfold optWalk
      simp only [Option.bind_eq_bind]
      cases optStep G o e with
      | none => rfl
      | some c' =>
          simp only [Option.bind_some, Option.map_some]
          rw [← htake]
          exact optWalk_eq_ifold G sch _ (i + 1) _ rfl

end EgWalker
