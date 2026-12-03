import EgWalker.Proofs.Clearing.FullClearing
import EgWalker.Proofs.Correctness

/-!
# A full-clearing executable and its strong list specification

`replayFullClearing` chooses its clearing point automatically: the last
schedule position after which the version is critical (`criticalAfter`), or
`0` if there is none. It then runs `replayClearedAt`, which drops every
tombstone at that point. Concurrent insertions after the clearing point are
unrestricted.

* `fullClearing_document_eq`: on every structurally valid graph it computes
  exactly the basic replay's document (also when that fails);
* `egWalkerFullClearing_satisfies_strong_list_spec`: it satisfies the strong
  list specification.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def egWalkerReplayFullClearing (G : EventGraph) : TaggedDocument :=
  ((replayFullClearing G).map (fun s => effectTaggedDocument s.items)).getD []

theorem lastCriticalPoint_spec (G sch : EventGraph) :
    lastCriticalPoint G sch = 0 ∨
      ∃ k e, lastCriticalPoint G sch = k + 1 ∧ sch[k]? = some e ∧
        criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true := by
  unfold lastCriticalPoint
  cases hf : (List.range sch.length).reverse.find? (criticalAt G sch) with
  | none => left; rfl
  | some k =>
      right
      have hc : criticalAt G sch k = true := List.find?_some hf
      unfold criticalAt at hc
      cases he : sch[k]? with
      | none => rw [he] at hc; cases hc
      | some e => rw [he] at hc; exact ⟨k, e, rfl, he, hc⟩

/-- Clearing at a critical position detected by `criticalAfter` is exact. -/
theorem cleared_document_eq_of_critical (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat) (e : Event)
    (he : sch[k]? = some e) (hcrit : criticalAfter G (sch.take k) e (sch.drop (k + 1)) = true) :
    (replayClearedAt G (k + 1)).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState G).map (fun s => effectTaggedDocument s.items) := by
  obtain ⟨hbase, hfut⟩ := critical_hyps G sch k e he hcrit
  exact cleared_document_eq' G hvalid sch hsch (k + 1) hbase hfut

/-- **The full-clearing executable computes the basic replay's document** on
    every structurally valid graph. -/
theorem fullClearing_document_eq (G : EventGraph) (hvalid : StructurallyValid G) :
    (replayFullClearing G).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState G).map (fun s => effectTaggedDocument s.items) := by
  unfold replayFullClearing
  cases hsch : topologicalEvents G with
  | none =>
      have : replayEgWalkerState G = none := by unfold replayEgWalkerState; rw [hsch]; rfl
      rw [this]; rfl
  | some sch =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rcases lastCriticalPoint_spec G sch with h0 | ⟨k, e, hk, he, hcrit⟩
      · rw [h0]
        apply cleared_document_eq' G hvalid sch hsch 0
        · intro c _ x hx; simp at hx
        · intro f _ x hx; simp at hx
      · rw [hk]; exact cleared_document_eq_of_critical G hvalid sch hsch k e he hcrit

/-- **The full-clearing executable satisfies the strong list specification.** -/
theorem egWalkerFullClearing_satisfies_strong_list_spec :
    StrongListSpec egWalkerReplayFullClearing :=
  strongListSpec_of_tagged_eq _ fun G hv => (fullClearing_document_eq G hv).symm

/-! ## A concurrent-insertion example (kernel-checked)

After the critical version (event 3: `b` deleted, a trailing old tombstone),
replicas 1 and 2 concurrently insert `x` and `y` after `a`. This is outside
`cleared_document_eq_insertOrdered` (`insertOrderedFrom` is false). In the basic
replay both new records get the old tombstone `b` as right parent; after full
clearing they get `none`: the far right parent changed. The documents agree. -/

def fullExample : EventGraph :=
  [ { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' },
    { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 1 'b' },
    { id := ⟨1, 2⟩, parents := [⟨1, 1⟩], op := .delete 1 },
    { id := ⟨1, 3⟩, parents := [⟨1, 2⟩], op := .insert 1 'x' },
    { id := ⟨2, 0⟩, parents := [⟨1, 2⟩], op := .insert 1 'y' } ]

/-- The executable clears at event 3, and the insertions after it are concurrent. -/
theorem fullExample_point :
    (topologicalEvents fullExample).map (fun sch =>
      (lastCriticalPoint fullExample sch == 3) && !insertOrderedFrom fullExample sch 3) = some true := by
  decide

theorem fullExample_states_differ :
    (replayFullClearing fullExample).map (fun s => s.items.map MergeItem.rightParent) ≠
      (replayEgWalkerState fullExample).map (fun s => s.items.map MergeItem.rightParent) := by
  decide

theorem fullExample_documents_agree :
    (replayFullClearing fullExample).map (fun s => effectTaggedDocument s.items) =
      (replayEgWalkerState fullExample).map (fun s => effectTaggedDocument s.items) := by
  decide

end EgWalker
