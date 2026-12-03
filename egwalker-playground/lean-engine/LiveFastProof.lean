import LiveSessionProof
import LiveFast
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# The hash-indexed session step is exactly the verified session step

`extendFast_sim`: if a fast entry indexes a session entry (`FastRel`), then
`extendFast` and `extendEntry` give the same error, or both succeed with
entries that are again related, with **identical** `ReplayContext`s.
`fastSession_tagged` then transfers `fastFold_topo_tagged`. Only the `Std`
hash-map/hash-set lemmas and the standard axioms are used.
-/

namespace EgWalker

instance : LawfulBEq EventId where
  eq_of_beq h := (eid_beq_iff _ _).mp h
  rfl := (eid_beq_iff _ _).mpr rfl

/-- `fe` indexes `en`: same context, and the hash structures answer the same
lookups as the lists. -/
structure FastRel (fe : FastEntry) (en : Entry) : Prop where
  ctx : fe.ctx = en.ctx
  map : ∀ x, fe.map[x]? = en.table.lookup x
  applied : ∀ x, fe.applied.contains x = en.ctx.applied.any (fun ev => ev.id == x)
  version : ∀ x, fe.version.contains x = en.ctx.prepareVersion.contains x

theorem eid_beq_comm (x y : EventId) : (x == y) = (y == x) :=
  Bool.eq_iff_iff.mpr ⟨fun h => (eid_beq_iff _ _).mpr ((eid_beq_iff _ _).mp h).symm,
    fun h => (eid_beq_iff _ _).mpr ((eid_beq_iff _ _).mp h).symm⟩

/-- A reversed accumulator with its member set represents `acc`. -/
def AccRel (st : IdAcc) (acc : List EventId) : Prop :=
  st.1.reverse = acc ∧ ∀ y, st.2.contains y = acc.contains y

theorem addId_rel {st : IdAcc} {acc : List EventId} (h : AccRel st acc) (x : EventId) :
    AccRel (addId st x) (if acc.contains x then acc else acc ++ [x]) := by
  unfold addId
  rw [h.2 x]
  by_cases hx : acc.contains x = true
  · simp only [hx, ite_true]; exact h
  · simp only [hx, Bool.false_eq_true, ite_false]
    refine ⟨by simp [h.1], fun y => ?_⟩
    rw [Std.HashSet.contains_insert, h.2 y, List.contains_append, List.contains_cons,
      List.contains_nil, Bool.or_false, eid_beq_comm x y]
    exact Bool.or_comm _ _

theorem foldl_addId_rel (L : List EventId) : ∀ (st : IdAcc) (acc : List EventId),
    AccRel st acc → AccRel (L.foldl addId st) (unionIds acc L) := by
  induction L with
  | nil => intro st acc h; exact h
  | cons x rest ih =>
      intro st acc h
      exact ih _ _ (addId_rel h x)

theorem pvFast_rel (m : Std.HashMap EventId (List EventId)) (T : List (EventId × List EventId))
    (hm : ∀ x, m[x]? = T.lookup x) (e : Event) : AccRel (pvFast m e) (pvFromTable T e) := by
  unfold pvFast pvFromTable
  suffices ∀ (ps : List EventId) (st : IdAcc) (acc : List EventId), AccRel st acc →
      AccRel (ps.foldl (fun st p => (m[p]?.getD []).foldl addId (addId st p)) st)
        (ps.foldl (fun acc p => unionIds (unionIds acc [p]) ((T.lookup p).getD [])) acc) from
    this e.parents _ _ ⟨rfl, fun _ => by simp⟩
  intro ps
  induction ps with
  | nil => intro st acc h; exact h
  | cons p rest ih =>
      intro st acc h
      apply ih
      dsimp only
      rw [hm p]
      exact foldl_addId_rel _ _ _ (addId_rel h p)

theorem changePrepareFast_eq (s : MergeState) (applied : EventGraph)
    (old new : Std.HashSet EventId) (oldL newL : List EventId)
    (ho : ∀ x, old.contains x = oldL.contains x) (hn : ∀ x, new.contains x = newL.contains x) :
    changePrepareFast s applied old new = changePrepareVersion s applied oldL newL := by
  unfold changePrepareFast changePrepareVersion eventsToRetreat eventsToAdvance
  simp only [ho, hn]

/-- **The fast step simulates the session step exactly.** -/
theorem extendFast_sim (fe : FastEntry) (en : Entry) (e : Event) (h : FastRel fe en) :
    match extendFast fe e, extendEntry en e with
    | .ok fe', .ok en' => FastRel fe' en' ∧ fe'.ctx = en'.ctx
    | .error a, .error b => a = b
    | _, _ => False := by
  have hpv := pvFast_rel fe.map en.table h.map e
  have hT : (pvFast fe.map e).1.reverse = pvFromTable en.table e := hpv.1
  have hall : ((pvFast fe.map e).1.reverse.all (fun id => fe.applied.contains id)) =
      (pvFromTable en.table e).all (fun id => en.ctx.applied.any (fun ev => ev.id == id)) := by
    rw [hT]; simp only [h.applied]
  have hprep : (if (pvFast fe.map e).1.reverse.all (fun id => fe.applied.contains id) then
        changePrepareFast fe.ctx.merge fe.ctx.applied fe.version (pvFast fe.map e).2 else none) =
      prepareWith en.ctx.merge en.ctx.applied en.ctx.prepareVersion (pvFromTable en.table e) := by
    rw [hall, changePrepareFast_eq _ _ _ _ en.ctx.prepareVersion (pvFromTable en.table e)
      h.version hpv.2, h.ctx]
    rfl
  unfold extendFast extendEntry
  simp only [h.map]
  by_cases h1 : (en.table.lookup e.id).isSome = true
  · simp only [h1, ite_true]; rfl
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (e.parents.all fun p => (en.table.lookup p).isSome) = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, hprep]
      unfold replayOneEventWith
      cases hp : prepareWith en.ctx.merge en.ctx.applied en.ctx.prepareVersion
          (pvFromTable en.table e) with
      | none => rfl
      | some p =>
        cases ha : applyNewEvent p e with
        | none => simp only [bind, Option.bind, ha]; rfl
        | some merged =>
          simp only [bind, Option.bind, ha, pure]
          refine ⟨⟨by simp [h.ctx, hT], fun x => ?_, fun x => ?_, fun x => ?_⟩, by simp [h.ctx, hT]⟩
          · show (fe.map.insert e.id (pvFast fe.map e).1.reverse)[x]? =
              (en.table ++ [(e.id, pvFromTable en.table e)]).lookup x
            rw [Std.HashMap.getElem?_insert, List.lookup_append, hT, h.map x]
            by_cases hx : (e.id == x) = true
            · have hxe : x = e.id := ((eid_beq_iff _ _).mp hx).symm
              subst hxe
              have hfresh : en.table.lookup e.id = none := by
                cases hl : en.table.lookup e.id with
                | none => rfl
                | some _ => simp [hl] at h1
              simp [hfresh, List.lookup]
            · have hxe : (x == e.id) = false := by
                rw [eid_beq_comm]; simpa using hx
              simp only [hx, Bool.false_eq_true, ite_false]
              cases en.table.lookup x <;> simp [List.lookup, hxe]
          · show (fe.applied.insert e.id).contains x =
              (en.ctx.applied ++ [e]).any (fun ev => ev.id == x)
            rw [Std.HashSet.contains_insert, h.applied x, List.any_append, List.any_cons,
              List.any_nil, Bool.or_false]
            exact Bool.or_comm _ _
          · show ((pvFast fe.map e).2.insert e.id).contains x =
              (e.id :: pvFromTable en.table e).contains x
            rw [Std.HashSet.contains_insert, hpv.2 x, List.contains_cons, eid_beq_comm e.id x]
    · simp only [h2, Bool.not_false, ite_true]; rfl

/-- Folding `extendFast` from the empty entry: the context is the session's,
hence the verified memoized fold along the arrival order. -/
theorem foldFast_sim (L : EventGraph) : ∀ (fe : FastEntry) (en : Entry) (fe' : FastEntry),
    FastRel fe en → L.foldlM extendFast fe = .ok fe' →
    ∃ en', L.foldlM extendEntry en = .ok en' ∧ FastRel fe' en' := by
  induction L with
  | nil => intro fe en fe' h hf; cases hf; exact ⟨en, rfl, h⟩
  | cons e rest ih =>
      intro fe en fe' h hf
      have hs := extendFast_sim fe en e h
      simp only [List.foldlM_cons] at hf ⊢
      cases hx : extendFast fe e with
      | error a => rw [hx] at hf; cases hf
      | ok fe1 =>
        rw [hx] at hf hs
        cases hy : extendEntry en e with
        | error b => rw [hy] at hs; exact hs.elim
        | ok en1 =>
          rw [hy] at hs
          exact ih fe1 en1 fe' hs.1 hf

theorem emptyFast_rel : FastRel emptyFastEntry emptyEntry :=
  ⟨rfl, fun _ => by simp [emptyFastEntry, emptyEntry],
   fun _ => by simp [emptyFastEntry, emptyEntry, emptyReplayContext],
   fun _ => by simp [emptyFastEntry, emptyEntry, emptyReplayContext]⟩

theorem foldEntry_valid (L : EventGraph) : ∀ (M : EventGraph) (en en' : Entry),
    EntryFor en M → L.foldlM extendEntry en = .ok en' → EntryFor en' (M ++ L) := by
  induction L with
  | nil => intro M en en' h hf; cases hf; simpa using h
  | cons e rest ih =>
      intro M en en' h hf
      simp only [List.foldlM_cons] at hf
      cases hx : extendEntry en e with
      | error a => rw [hx] at hf; cases hf
      | ok en1 =>
        rw [hx] at hf
        have := ih (M ++ [e]) en1 en' (extendEntry_valid en en1 M e h hx) hf
        simpa using this

theorem emptyEntry_for : EntryFor emptyEntry [] := ⟨rfl, rfl⟩

/-- **End-to-end.** If the fast session accepts the events in arrival order `L`
(a topological order of a structurally valid graph `G` covering it) and the
replay of `G` succeeds, its tagged document is `replayEgWalkerTagged G`. -/
theorem fastSession_tagged (G L : EventGraph) (hvalid : StructurallyValid G)
    (ht : TopoOrder G L) (hcov : ∀ e ∈ G, e ∈ L) (s : MergeState)
    (hs : replayEgWalkerState G = some s) (fe : FastEntry)
    (hf : L.foldlM extendFast emptyFastEntry = .ok fe) :
    some (effectTaggedDocument fe.ctx.merge.items) = replayEgWalkerTagged G := by
  obtain ⟨en, hen, hrel⟩ := foldFast_sim L _ _ fe emptyFast_rel hf
  have hfor := foldEntry_valid L [] emptyEntry en emptyEntry_for hen
  rw [List.nil_append] at hfor
  rw [hrel.ctx]
  exact fastFold_topo_tagged G L hvalid ht hcov s hs en.ctx hfor.2

end EgWalker
