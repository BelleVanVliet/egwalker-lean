import EgWalker.Proofs.Clearing.ClearingKeys

/-!
# Full clearing: facts about the basic replay after a critical version

Builds `CPrep` (`ClearingInsert.lean`) for the prepared state of every
post-critical step of the basic replay:

* `tombChain`: the first kept record after an old tombstone is old, from
  `TombSucc` (no new record directly follows an old tombstone);
* `prep_closure`: the prepare version is closed under origins;
* `cprep_of`: all facts together, given the shape facts of the current state.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- From "the successor of an old tombstone is old" to "the first record after
    an old tombstone that is not an old tombstone is old". -/
theorem tombChain (O T : List EventId) (L : MergeItems)
    (hTS : ∀ j y p, j ≥ 1 → L[j - 1]? = some p → p.id ∈ T → L[j]? = some y → y.id ∈ O) :
    ∀ m j y, m = L.length - j → L[j]? = some y → y.id ∈ T →
      ∀ z, (dropIds T L)[sig T L j]? = some z → z.id ∈ O := by
  intro m
  induction m with
  | zero =>
      intro j y hm hy
      have : j < L.length := by
        rcases Nat.lt_or_ge j L.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hy; cases hy
      omega
  | succ m ih =>
      intro j y hm hy hyT z hz
      have hs := sig_succ_drop T L j y hy hyT
      rw [← hs] at hz
      cases hy1 : L[j + 1]? with
      | none =>
          have hl : L.length ≤ j + 1 := by
            rcases Nat.lt_or_ge (j + 1) L.length with h | h
            · rw [List.getElem?_eq_getElem h] at hy1; cases hy1
            · exact h
          have : sig T L (j + 1) = (dropIds T L).length := by
            rw [← sig_length]; unfold sig
            rw [List.take_of_length_le hl, List.take_of_length_le (Nat.le_refl _)]
          rw [this, List.getElem?_eq_none (Nat.le_refl _)] at hz; cases hz
      | some y1 =>
          have hy1O := hTS (j + 1) y1 y (by omega) (by simpa using hy) hyT hy1
          by_cases hy1T : y1.id ∈ T
          · exact ih (j + 1) y1 (by omega) hy1 hy1T z hz
          · rw [getElem_dropIds T L (j + 1) y1 hy1 hy1T] at hz; cases hz; exact hy1O

section
variable {G : EventGraph} {pre : EventGraph} {T : List EventId} {D0 : List RecordedDeletion}

theorem tombSucc_stepState (b : ReplayContext) (e : Event) (hTS : TombSucc pre T b.merge.items) :
    TombSucc pre T (stepState G b e).items := by
  intro j y p hj hp hpT hy
  have h1 := stepState_getElem (G := G) b e (j - 1)
  have h2 := stepState_getElem (G := G) b e j
  rw [hp] at h1; rw [hy] at h2
  cases hq1 : b.merge.items[j - 1]? with
  | none => rw [hq1] at h1; cases h1
  | some p0 =>
      cases hq2 : b.merge.items[j]? with
      | none => rw [hq2] at h2; cases h2
      | some y0 =>
          rw [hq1] at h1; rw [hq2] at h2
          simp only [Option.map_some, Option.some.injEq] at h1 h2
          rw [h2]; exact hTS j y0 p0 hj hq1 (h1 ▸ hpT) hq2

/-- The prepare version of a step is closed under origins. -/
theorem prep_closure (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (pre' post' : EventGraph) (e : Event) (ctx : ReplayContext) (hs : s = pre' ++ e :: post')
    (hr : pre'.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    ∀ x ∈ (stepState G ctx e).items, x.prepareCount > 0 → ∀ w, x.originLeft = some w →
      ∀ y ∈ (stepState G ctx e).items, y.id = w → y.prepareCount > 0 := by
  have ho := originsCausal_prefix G s hvalid ht pre' [] (e :: post') emptyReplayContext ctx
    (by rw [hs]; simp) rfl (walkInvariant_empty G)
    (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hr
  have happ : ctx.applied = pre' := (replayFold_prefix_shape G pre' ctx hr).1
  intro x hx hpos w hw y hy hyw
  obtain ⟨x', hx', hid, hol, _, hcnt⟩ := mem_normalize _ _ _ x hx
  have hxV : x'.id ∈ parentVersionIds G e := by
    rw [hcnt] at hpos
    unfold expectedCountOf at hpos
    cases hc : (parentVersionIds G e).contains x'.id
    · rw [hc] at hpos; simp at hpos
    · exact (contains_eq_true_iff _ _).mp hc
  obtain ⟨e', he', heid, hl, _⟩ := ho x' hx'
  rw [happ] at he'
  have he'G : e' ∈ G := ht.sub e' (by rw [hs]; exact List.mem_append_left _ he')
  have hwV : w ∈ parentVersionIds G e := by
    apply causalClosureIds_trans G hvalid.2.1 e.parents e' he'G
    · rw [heid]; exact hxV
    · exact hl w (by rw [← hol]; exact hw)
  obtain ⟨y', _, hyid, _, _, hycnt⟩ := mem_normalize _ _ _ y hy
  rw [hycnt]
  unfold expectedCountOf
  rw [show (parentVersionIds G e).contains y'.id = true from
    (contains_eq_true_iff _ _).mpr (hyid ▸ hyw ▸ hwV)]
  simp only [ite_true]; omega

/-- **The prepared basic state satisfies `CPrep`.** -/
theorem cprep_of (hvalid : StructurallyValid G) (s : EventGraph) (ht : TopoOrder G s)
    (hF : PreFacts pre [] T D0) (mid rest : EventGraph) (e : Event)
    (hs : s = pre ++ mid ++ e :: rest) (b : ReplayContext)
    (hr : (pre ++ mid).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hI : PostInv pre [] T D0 b) (hTS : TombSucc pre T b.merge.items)
    (hsh : ShapeFacts (pre.map Event.id) T b.merge.items)
    (hfut : ∀ x ∈ pre.map Event.id, x ∈ parentVersionIds G e) :
    CPrep (pre.map Event.id) T (stepState G b e).items := by
  have hs' : s = (pre ++ mid) ++ e :: rest := by rw [hs]
  have hk3 : (stepState G b e).items.map k3 = b.merge.items.map k3 := normalize_k3 _ _ _
  have hshP := shape_congr _ T (idOl_of_k3 hk3).symm hsh
  refine ⟨hshP, hF.Tpre, ?_, ?_, ?_, prep_closure hvalid s ht (pre ++ mid) rest e b hs' hr⟩
  · intro x hx hxO hc
    exact old_count_pos (G := G) (pre := pre) b e hfut x hx hc hxO
  · intro x hx hxT; exact tomb_count hF b hI e hfut x hx hxT
  · intro j y hy hyT z hz
    exact tombChain _ T _ (tombSucc_stepState (G := G) b e hTS) _ j y rfl hy hyT z hz

end

end EgWalker
