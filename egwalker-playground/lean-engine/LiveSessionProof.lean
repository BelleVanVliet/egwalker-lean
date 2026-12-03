import EgWalker.Proofs.Optimization.PartialReplay
import EgWalker.Proofs.Optimization.FastReplayEquiv
import LiveSession

/-!
# Correctness of the incremental live session (playground-only proof)

Two facts connect `LiveSession.lean` to the verified replay; no EgWalker/
definition or theorem is changed.

* `fastFold_topo_tagged`: along **any** topological order `L` covering a
  structurally valid graph `G`, the memoized fold gives `replayEgWalkerTagged G`
  (when the replay of `G` succeeds). Reuses `closureTable_verEq`, `fast_step`,
  `lockstep`, `fastFold_eq_ifold`, `ifold_const` and `partial_replay`.
* `extendEntry_valid`: the session's step keeps the invariant that an entry is
  `closureTable L` and `fastFold (closureTable L) L emptyReplayContext`.
-/

namespace EgWalker

theorem fastFold_topo_tagged (G L : EventGraph) (hvalid : StructurallyValid G)
    (ht : TopoOrder G L) (hcov : ∀ e ∈ G, e ∈ L) (s : MergeState)
    (hs : replayEgWalkerState G = some s) (c : ReplayContext)
    (hf : fastFold (closureTable L) L emptyReplayContext = some c) :
    some (effectTaggedDocument c.merge.items) = replayEgWalkerTagged G := by
  have hW : ∀ e ∈ L, VerEq (parentVersionIds G e) (((closureTable L).lookup e.id).getD []) := by
    intro e he
    obtain ⟨T, hT, hV⟩ := closureTable_verEq G hvalid L ht L.length (Nat.le_refl _) e
      (by rw [List.take_length]; exact he)
    rw [List.take_length] at hT
    rw [hT, Option.getD_some]
    intro y; exact (hV y).symm
  have H := lockstep L (fun _ => replayOneEvent G)
    (fun _ c e => replayOneEventWith (((closureTable L).lookup e.id).getD []) c e)
    (fun _ => CtxRel) (fun _ e c₁ c₂ he hrel => fast_step G _ (hW e (List.mem_of_getElem? he)) c₁ c₂ hrel)
    L 0 emptyReplayContext emptyReplayContext (by simp) ⟨rfl, rfl, fun _ => rfl⟩
  rw [← fastFold_eq_ifold, hf, ifold_const] at H
  obtain ⟨c', h', htag⟩ := partial_replay G hvalid s hs [] L (by simpa using ht)
    (by simpa using hcov) emptyReplayContext rfl
  rw [h'] at H
  cases H with
  | some hrel => rw [← hrel.1]; exact htag

/-- `fastFold` over an appended list. -/
theorem fastFold_append (T : List (EventId × List EventId)) :
    ∀ (L M : EventGraph) (c : ReplayContext),
      fastFold T (L ++ M) c = (fastFold T L c).bind (fastFold T M)
  | [], _, _ => rfl
  | e :: rest, M, c => by
      simp only [List.cons_append, fastFold, Option.bind_eq_bind]
      cases replayOneEventWith ((T.lookup e.id).getD []) c e with
      | none => rfl
      | some c' => exact fastFold_append T rest M c'

/-- Extending the table by a key outside `L` does not change the fold along `L`. -/
theorem fastFold_table_ext (T : List (EventId × List EventId)) (x : EventId × List EventId) :
    ∀ (L : EventGraph) (c : ReplayContext), (∀ e ∈ L, (T.lookup e.id).isSome) →
      fastFold (T ++ [x]) L c = fastFold T L c
  | [], _, _ => rfl
  | e :: rest, c, h => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h e (by simp))
      simp only [fastFold, lookup_append_some T [x] e.id v hv, hv, Option.getD_some]
      cases replayOneEventWith v c e with
      | none => rfl
      | some c' =>
          show fastFold (T ++ [x]) rest c' = fastFold T rest c'
          exact fastFold_table_ext T x rest c' (fun y hy => h y (by simp [hy]))

/-- The invariant of a session entry for arrival order `L`. -/
def EntryFor (en : Entry) (L : EventGraph) : Prop :=
  en.table = closureTable L ∧ fastFold (closureTable L) L emptyReplayContext = some en.ctx

theorem lookup_isSome_of_mem (l : List (EventId × List EventId)) (k : EventId)
    (h : k ∈ l.map Prod.fst) : (l.lookup k).isSome := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      cases hk : k == a.1 with
      | true => simp [List.lookup, hk]
      | false =>
          simp only [List.lookup, hk]
          apply ih
          simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · subst h; simp [(eid_beq_iff _ _).mpr rfl] at hk
          · exact h

theorem closureTable_lookup_isSome (L : EventGraph) : ∀ e ∈ L, ((closureTable L).lookup e.id).isSome := by
  intro e he
  apply lookup_isSome_of_mem
  rw [closureTable_keys]; exact List.mem_map_of_mem he

theorem extendEntry_valid (en en' : Entry) (L : EventGraph) (e : Event) (hinv : EntryFor en L)
    (h : extendEntry en e = .ok en') : EntryFor en' (L ++ [e]) := by
  obtain ⟨htab, hf⟩ := hinv
  unfold extendEntry at h
  by_cases h1 : (en.table.lookup e.id).isSome = true
  · simp [h1] at h
  · simp only [h1] at h
    by_cases h2 : (e.parents.all (fun p => (en.table.lookup p).isSome)) = true
    · simp only [h2, Bool.not_true] at h
      cases hrun : replayOneEventWith (pvFromTable en.table e) en.ctx e with
      | none => simp [hrun] at h
      | some ctx =>
        simp [hrun] at h
        subst h
        refine ⟨by rw [closureTable_append, htab], ?_⟩
        rw [closureTable_append, fastFold_append,
          fastFold_table_ext _ _ L _ (closureTable_lookup_isSome L), hf]
        have hfresh : (closureTable L).lookup e.id = none := by
          rw [← htab]
          cases hx : en.table.lookup e.id with
          | none => rfl
          | some _ => simp [hx] at h1
        have hl : ((closureTable L ++ [(e.id, pvFromTable (closureTable L) e)]).lookup e.id) =
            some (pvFromTable (closureTable L) e) := by
          rw [List.lookup_append, hfresh]
          simp [List.lookup, (eid_beq_iff _ _).mpr rfl]
        rw [Option.bind_some]
        simp only [fastFold]
        rw [hl, Option.getD_some, ← htab, hrun]
        rfl
    · simp [h2] at h

end EgWalker
