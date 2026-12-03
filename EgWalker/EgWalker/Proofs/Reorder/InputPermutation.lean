import EgWalker.Proofs.Causal.SchedulePrefix
import EgWalker.Proofs.Correctness
import EgWalker.Proofs.Optimization.OptimizedFast
import EgWalker.Proofs.Optimization.FastReplayEquiv
import EgWalker.Proofs.Tombstone.TombstoneOnline
import EgWalker.Proofs.Clearing.FullClearingSpec
import EgWalker.Proofs.Clearing.RepeatedFullClearing

/-!
# Input-permutation independence

`EventGraph` is a `List Event`, so one mathematical event graph has many list
representations. Replicas receive events in different network orders, so the
executable must not depend on which representation it is given.

This is different from `order_independence` (`Reorder/OrderIndependence.lean`),
which fixes one input list and varies the *topological traversal* of it.
Here the traversal is fixed (the executable's deterministic scheduler) and the
*input list* is permuted.

**Main result** (`replayEgWalkerState_perm`): if `G` and `H` are permutations of
each other, the executable replay returns the same result on both, including
the same failure (`none`). No validity hypothesis is needed: when replay
succeeds, the schedule itself certifies that event IDs are unique.

The proof only combines existing facts:

1. *Scheduling.* `nextReadyEvent` returns the unique `eventIdLess`-least ready
   event (`nextReadyEvent_isMin`, `nextReadyEvent_of_isMin`); being least and
   ready depends on the graph only through membership, so the schedule is
   identical for `G` and `H`.
2. *Causal context.* A parent version computed in `G` or in `H` can differ as a
   list, but has the same members (`mem_causalClosureIds_iff`,
   `mem_expandParentsOnce`), and replay inspects versions only through
   membership (`replayFold_congr`).

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Causal closure has permutation-invariant membership -/

theorem expandRounds_perm_mem {G H : EventGraph} (hp : G.Perm H) (F : List EventId) :
    ∀ (k : Nat) (x : EventId), x ∈ expandRounds G F k ↔ x ∈ expandRounds H F k := by
  intro k
  induction k with
  | zero => intro x; exact Iff.rfl
  | succ k ih =>
      intro x
      simp only [expandRounds, mem_expandParentsOnce, ih, hp.mem_iff]

/-- Parent versions computed in permuted graphs have the same members. -/
theorem parentVersionIds_perm {G H : EventGraph} (hp : G.Perm H) (e : Event) :
    VerEq (parentVersionIds G e) (parentVersionIds H e) := by
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [contains_eq_true_iff, contains_eq_true_iff]
  unfold parentVersionIds
  rw [mem_causalClosureIds_iff, mem_causalClosureIds_iff, hp.length_eq]
  exact expandRounds_perm_mem hp _ _ _

/-! ## The scheduler is permutation-invariant -/

private theorem isMinReady_perm {G H : EventGraph} (hp : G.Perm H) {done : EventGraph}
    {m : Event} (h : IsMinReady G done m) : IsMinReady H done m :=
  ⟨hp.mem_iff.mp h.1, h.2.1, fun e he => h.2.2 e (hp.mem_iff.mpr he)⟩

/-- With unique IDs, both lists pick the same least ready event. -/
theorem nextReadyEvent_perm {G H : EventGraph} (hp : G.Perm H)
    (hnd : (G.map Event.id).Nodup) (done : EventGraph) :
    nextReadyEvent G done = nextReadyEvent H done := by
  have hndH : (H.map Event.id).Nodup := (hp.map Event.id).nodup_iff.mp hnd
  cases hG : nextReadyEvent G done with
  | none =>
      cases hH : nextReadyEvent H done with
      | none => rfl
      | some m =>
          have := nextReadyEvent_of_isMin G done hnd m
            (isMinReady_perm hp.symm (nextReadyEvent_isMin H done m hH))
          rw [hG] at this; cases this
  | some m =>
      exact (nextReadyEvent_of_isMin H done hndH m
        (isMinReady_perm hp (nextReadyEvent_isMin G done m hG))).symm

theorem topologicalEvents_perm {G H : EventGraph} (hp : G.Perm H)
    (hnd : (G.map Event.id).Nodup) :
    topologicalEvents G = topologicalEvents H := by
  have htick : schedTick G = schedTick H := by
    funext done n
    simp only [schedTick, nextReadyEvent_perm hp hnd done]
  rw [topologicalEvents_eq_schedTick, topologicalEvents_eq_schedTick, hp.length_eq, htick]

/-- Pigeonhole: a duplicate-free list contained in a list that is no longer
    forces that list to be duplicate-free too. (Core Lean provides the
    inequality `List.Nodup.length_le_of_subset`, but not this converse form.) -/
theorem nodup_of_subset_of_length_le {α} [DecidableEq α] :
    ∀ (l₂ l₁ : List α), l₁.Nodup → l₁ ⊆ l₂ → l₂.length ≤ l₁.length → l₂.Nodup := by
  intro l₂
  induction l₂ with
  | nil => intro _ _ _ _; exact List.nodup_nil
  | cons b t ih =>
      intro l₁ hnd hsub hlen
      have hbt : b ∉ t := by
        intro hb
        have : l₁ ⊆ t := by
          intro x hx
          rcases List.mem_cons.mp (hsub hx) with rfl | h
          · exact hb
          · exact h
        have := hnd.length_le_of_subset this
        simp at hlen; omega
      have hsub' : l₁.erase b ⊆ t := by
        intro x hx
        have hx' := (hnd.mem_erase_iff).mp hx
        rcases List.mem_cons.mp (hsub hx'.2) with h | h
        · exact absurd h hx'.1
        · exact h
      have hlen' : t.length ≤ (l₁.erase b).length := by
        rw [List.length_erase]; split <;> simp at hlen <;> omega
      exact List.nodup_cons.mpr ⟨hbt, ih _ (hnd.erase b) hsub' hlen'⟩

/-- A successful schedule certifies that the input has unique event IDs:
    it lists `G.length` distinct IDs, all taken from `G`. -/
theorem uniqueIds_of_topologicalEvents {G sch : EventGraph}
    (hsch : topologicalEvents G = some sch) : UniqueIds G := by
  have hlen := topologicalEvents_length G sch hsch
  have hnd := topologicalEvents_unique_ids G sch hsch
  have hsub : sch.map Event.id ⊆ G.map Event.id := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨e, topologicalEvents_only_input_events G sch e hsch he, rfl⟩
  exact nodup_of_subset_of_length_le _ _ hnd hsub (by simp [hlen])

/-! ## Executable replay is permutation-invariant -/

private theorem replayEgWalkerState_perm_some {G H : EventGraph} (hp : G.Perm H)
    {s : MergeState} (h : replayEgWalkerState G = some s) :
    replayEgWalkerState H = some s := by
  unfold replayEgWalkerState at h ⊢
  cases hsch : topologicalEvents G with
  | none => simp [hsch] at h
  | some sch =>
      rw [← topologicalEvents_perm hp (uniqueIds_of_topologicalEvents hsch), hsch]
      cases hf : sch.foldlM (replayOneEvent G) emptyReplayContext with
      | none => simp [hsch, hf] at h
      | some ctx =>
          obtain ⟨c₂, hc₂, hrel⟩ := replayFold_congr G H sch emptyReplayContext
            emptyReplayContext ctx (fun e _ => parentVersionIds_perm hp e)
            ⟨rfl, rfl, fun _ => rfl⟩ hf
          simp only [hsch, hf, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at h
          simp [hc₂, ← hrel.1, h]

/-- **Input-permutation independence of the executable merge state.**
    Two lists containing the same events (as a multiset) replay to the same
    internal merge state, or both fail. No validity hypothesis is required. -/
theorem replayEgWalkerState_perm {G H : EventGraph} (hp : G.Perm H) :
    replayEgWalkerState G = replayEgWalkerState H := by
  cases hG : replayEgWalkerState G with
  | some s => exact (replayEgWalkerState_perm_some hp hG).symm
  | none =>
      cases hH : replayEgWalkerState H with
      | none => rfl
      | some s =>
          rw [replayEgWalkerState_perm_some hp.symm hH] at hG
          cases hG

/-- **Input-permutation independence (tagged document).** Event identities and
    characters of the merged document do not depend on the order in which the
    events were received. -/
theorem replay_input_permutation {G H : EventGraph} (hp : G.Perm H) :
    replayEgWalkerTagged G = replayEgWalkerTagged H := by
  unfold replayEgWalkerTagged
  rw [replayEgWalkerState_perm hp]

/-- Input-permutation independence of the plain-text document. -/
theorem replayEgWalker_input_permutation {G H : EventGraph} (hp : G.Perm H) :
    replayEgWalker G = replayEgWalker H := by
  unfold replayEgWalker
  rw [replayEgWalkerState_perm hp]

/-- The total replay used by the main correctness theorem
    (`egWalker_satisfies_strong_list_spec`) is input-permutation independent. -/
theorem egWalkerReplay_input_permutation {G H : EventGraph} (hp : G.Perm H) :
    egWalkerReplay G = egWalkerReplay H := by
  show (replayEgWalkerTagged G).getD [] = (replayEgWalkerTagged H).getD []
  rw [replay_input_permutation hp]

/-! ## Structural validity is permutation-invariant -/

theorem happensBefore_perm {G H : EventGraph} (hp : G.Perm H) (a b : EventId) :
    HappensBefore G a b ↔ HappensBefore H a b :=
  ⟨happensBefore_mono G H (fun _ hx => hp.mem_iff.mp hx) a b,
   happensBefore_mono H G (fun _ hx => hp.mem_iff.mpr hx) a b⟩

theorem structurallyValid_perm {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) : StructurallyValid H := by
  obtain ⟨hu, hvp, hac⟩ := hvalid
  refine ⟨(hp.map Event.id).nodup_iff.mp hu, ?_, ?_⟩
  · intro e he p hpar
    obtain ⟨q, hq, hqid⟩ := hvp e (hp.mem_iff.mpr he) p hpar
    exact ⟨q, hp.mem_iff.mp hq, hqid⟩
  · intro e he hcyc
    exact hac e (hp.mem_iff.mpr he) ((happensBefore_perm hp _ _).mpr hcyc)

/-! ## Optimized executables

Each optimization is already proved equal to the basic replay (state or tagged
document) by an existing theorem, so its input-permutation independence is a
three-step chain: optimization on `G` = basic on `G` = basic on `H` =
optimization on `H`. Where the existing equivalence needs structural validity,
so does the corollary (validity of `H` follows by `structurallyValid_perm`). -/

/-- Critical-version optimized replay (unconditional, like `optimized_replay_eq`). -/
theorem replayOptState_input_permutation {G H : EventGraph} (hp : G.Perm H) :
    replayOptState G = replayOptState H := by
  rw [optimized_replay_eq, optimized_replay_eq, replayEgWalkerState_perm hp]

theorem replayOptFastState_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    replayOptFastState G = replayOptFastState H := by
  rw [optimized_fast_eq G hvalid, optimized_fast_eq H (structurallyValid_perm hp hvalid),
    replayEgWalkerState_perm hp]

theorem replayOptMemoState_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    replayOptMemoState G = replayOptMemoState H := by
  rw [optimized_memo_eq G hvalid, optimized_memo_eq H (structurallyValid_perm hp hvalid),
    replayEgWalkerState_perm hp]

theorem replayFastState_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    replayFastState G = replayFastState H := by
  rw [fast_replay_eq G hvalid, fast_replay_eq H (structurallyValid_perm hp hvalid),
    replayEgWalkerState_perm hp]

/-- Online tombstone compression: same tagged document for permuted inputs. -/
theorem replayCompressedOnline_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    (replayCompressedOnline G).map (fun s => effectTaggedDocument s.items) =
      (replayCompressedOnline H).map (fun s => effectTaggedDocument s.items) := by
  rw [online_document_eq G hvalid, online_document_eq H (structurallyValid_perm hp hvalid),
    replay_input_permutation hp]

/-- Full tombstone clearing: same tagged document for permuted inputs. -/
theorem replayFullClearing_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    (replayFullClearing G).map (fun s => effectTaggedDocument s.items) =
      (replayFullClearing H).map (fun s => effectTaggedDocument s.items) := by
  rw [fullClearing_document_eq G hvalid,
    fullClearing_document_eq H (structurallyValid_perm hp hvalid), replayEgWalkerState_perm hp]

/-- Repeated full tombstone clearing: same tagged document for permuted inputs. -/
theorem replayRepeatedClearing_input_permutation {G H : EventGraph} (hp : G.Perm H)
    (hvalid : StructurallyValid G) :
    (replayRepeatedClearing G).map (fun s => effectTaggedDocument s.items) =
      (replayRepeatedClearing H).map (fun s => effectTaggedDocument s.items) := by
  rw [repeatedClearing_document_eq G hvalid,
    repeatedClearing_document_eq H (structurallyValid_perm hp hvalid),
    replayEgWalkerState_perm hp]

end EgWalker
