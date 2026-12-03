import EgWalker.Proofs.Reorder.ScheduleIndependence
import EgWalker.Proofs.Spec.ConditionalSpec

/-!
# Non-vacuity of the validity hypothesis

1. `validIndices_of_replay`: the converse of `walk_succeeds`. Under the local
   restriction hypothesis, a successful replay of a structurally valid graph
   implies `ValidIndices egWalkerReplayTotal`. So `ValidEventGraph` holds
   exactly for the structurally valid graphs on which the executable succeeds
   (`validEventGraph_iff_replay_succeeds`).
2. `concurrentExample_valid`: a concrete graph with two concurrent insertions
   (and a later insertion depending on both) satisfies `ValidEventGraph`. The
   specification hypothesis is therefore not vacuous on concurrent histories.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- **Converse of `walk_succeeds`.** -/
theorem validIndices_of_replay (X : EventGraph) (hB : RestrictsBelow X)
    (hvalid : StructurallyValid X) (s : MergeState) (hrun : replayEgWalkerState X = some s) :
    ValidIndices egWalkerReplayTotal X := by
  have hrun0 := hrun
  unfold replayEgWalkerState at hrun0
  cases hsch : topologicalEvents X with
  | none => simp [hsch] at hrun0
  | some sch =>
  cases hf : sch.foldlM (replayOneEvent X) emptyReplayContext with
  | none => simp [hsch, hf] at hrun0
  | some ctx =>
  intro d hd
  have hdS := event_in_schedule X sch hvalid hsch d hd
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hdS
  rw [hsplit, List.foldlM_append] at hf
  cases hp : pre.foldlM (replayOneEvent X) emptyReplayContext with
  | none => rw [hp] at hf; simp at hf
  | some c =>
  rw [hp] at hf
  change (d :: post).foldlM (replayOneEvent X) c = some ctx at hf
  simp only [List.foldlM_cons] at hf
  cases hs : replayOneEvent X c d with
  | none => rw [hs] at hf; simp at hf
  | some c' =>
  obtain ⟨prepared, m, hprep, happ, _⟩ := (replayOneEvent_iff_witness X c c' d).mp hs
  obtain ⟨sY, hsY, hdocY⟩ := prepare_reconstruction X hB sch pre post d c prepared hvalid hsch
    hsplit hp hprep
  have htotal : egWalkerReplayTotal (eventsBefore X d) = prepareTaggedDocument prepared.items := by
    unfold egWalkerReplayTotal replayEgWalkerTagged
    rw [eventsBefore_eq_causalPast X hvalid.2.1, hsY]
    exact hdocY
  have hv := apply_index_valid prepared m d happ
  rw [htotal]
  exact hv

/-- Validity is exactly "structurally valid and the executable succeeds"
    (given the local restriction hypothesis, e.g. from `InsertionSwapLaw`). -/
theorem validEventGraph_iff_replay_succeeds (X : EventGraph) (hB : RestrictsBelow X)
    (hvalid : StructurallyValid X) :
    ValidEventGraph egWalkerReplayTotal X ↔ ∃ s, replayEgWalkerState X = some s := by
  constructor
  · intro h; exact walk_succeeds X hB hvalid h.2
  · rintro ⟨s, hs⟩; exact ⟨hvalid, validIndices_of_replay X hB hvalid s hs⟩

/-! ## A concrete concurrent history -/

/-- Two replicas insert concurrently into an empty document; a third event
    (by replica 1) has both as parents and inserts between them. -/
def nvA : Event := { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' }
def nvB : Event := { id := ⟨2, 0⟩, parents := [], op := .insert 0 'b' }
def nvC : Event := { id := ⟨1, 1⟩, parents := [⟨1, 0⟩, ⟨2, 0⟩], op := .insert 1 'c' }
def concurrentNV : EventGraph := [nvA, nvB, nvC]

theorem concurrentNV_structurallyValid : StructurallyValid concurrentNV := by
  refine ⟨by show (concurrentNV.map Event.id).Nodup; decide, ?_, ?_⟩
  · intro e he p hp
    simp [concurrentNV] at he
    rcases he with rfl | rfl | rfl
    · simp [nvA] at hp
    · simp [nvB] at hp
    · simp [nvC] at hp
      rcases hp with rfl | rfl
      · exact ⟨nvA, by simp [concurrentNV], rfl⟩
      · exact ⟨nvB, by simp [concurrentNV], rfl⟩
  · intro e he hcyc
    have hrank : ∀ e ∈ concurrentNV, ∀ p ∈ e.parents, p.seq < e.id.seq := by
      intro e he p hp
      simp [concurrentNV] at he
      rcases he with rfl | rfl | rfl <;> simp [nvA, nvB, nvC] at hp ⊢
      rcases hp with rfl | rfl <;> decide
    have := happensBefore_seq_lt concurrentNV hrank _ _ hcyc
    omega

/-- The two insertions `nvA` and `nvB` are concurrent. -/
theorem concurrentNV_concurrent : Concurrent concurrentNV nvA.id nvB.id := by
  have hrank : ∀ e ∈ concurrentNV, ∀ p ∈ e.parents, p.seq < e.id.seq := by
    intro e he p hp
    simp [concurrentNV] at he
    rcases he with rfl | rfl | rfl <;> simp [nvA, nvB, nvC] at hp ⊢
    rcases hp with rfl | rfl <;> decide
  refine ⟨by decide, ?_, ?_⟩
  · intro h; have := happensBefore_seq_lt concurrentNV hrank _ _ h
    simp [nvA, nvB] at this
  · intro h; have := happensBefore_seq_lt concurrentNV hrank _ _ h
    simp [nvA, nvB] at this

/-- **Non-vacuity.** The concurrent history satisfies the paper's full validity
    condition for the real executable. -/
theorem concurrentNV_valid : ValidEventGraph egWalkerReplayTotal concurrentNV := by
  refine ⟨concurrentNV_structurallyValid, ?_⟩
  intro e he
  rw [eventsBefore_eq_causalPast concurrentNV concurrentNV_structurallyValid.2.1]
  simp [concurrentNV] at he
  rcases he with rfl | rfl | rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · show 1 ≤ (egWalkerReplayTotal (causalPast concurrentNV nvC.parents)).length
    exact Nat.le_of_ble_eq_true rfl

end EgWalker
