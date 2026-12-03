import EgWalker.Tombstones

/-!
# Tombstone clearing: literal state equality is false

A machine-checked counterexample. It shows why tombstone clearing needs a
simulation *up to metadata*, not the state equality used for history
clearing (`optimized_replay_eq`).

Graph `tombExample` (replica 1, a single causal chain):

1. insert `a` at 0
2. insert `b` at 1
3. delete index 1 (deletes `b`); the version after this event is critical
4. insert `x` at 1

* Basic replay: when `x` is integrated, the first present record after its gap
  is the tombstone `b`, whose `originLeft` is `a = originLeft x`. So
  `x.rightParent = some b` (`basic_rightParent`).
* Clearing tombstones after event 3 removes `b`. Then `x.rightParent = none`
  (`cleared_rightParent`), so the states differ (`tomb_states_differ`).
* The visible documents agree (`tomb_documents_agree`): both are `"ax"`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def tombExample : EventGraph :=
  [ { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' },
    { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 1 'b' },
    { id := ⟨1, 2⟩, parents := [⟨1, 1⟩], op := .delete 1 },
    { id := ⟨1, 3⟩, parents := [⟨1, 2⟩], op := .insert 1 'x' } ]

/-- The version after the third scheduled event is critical. -/
theorem tombExample_critical :
    (topologicalEvents tombExample).map (fun sch =>
      match sch[2]? with
      | some e => criticalAfter tombExample (sch.take 2) e (sch.drop 3)
      | none => false) = some true := by decide

theorem basic_rightParent :
    (replayEgWalkerState tombExample).map
      (fun s => (findMergeItem s.items ⟨1, 3⟩).map MergeItem.rightParent) =
      some (some (some ⟨1, 1⟩)) := by decide

theorem cleared_rightParent :
    (replayClearedAt tombExample 3).map
      (fun s => (findMergeItem s.items ⟨1, 3⟩).map MergeItem.rightParent) =
      some (some none) := by decide

theorem tomb_states_differ :
    (replayClearedAt tombExample 3).map
        (fun s => (findMergeItem s.items ⟨1, 3⟩).map MergeItem.rightParent) ≠
      (replayEgWalkerState tombExample).map
        (fun s => (findMergeItem s.items ⟨1, 3⟩).map MergeItem.rightParent) := by
  rw [basic_rightParent, cleared_rightParent]; decide

theorem tomb_documents_agree :
    (replayClearedAt tombExample 3).map (fun s => effectText s.items) = replayEgWalker tombExample ∧
      replayEgWalker tombExample = some ['a', 'x'] := by
  decide

end EgWalker
