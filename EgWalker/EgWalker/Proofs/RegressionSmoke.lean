import EgWalker.ReplayEngine

namespace EgWalker

/-!
Regression tests for executable normalization and basic replay.

These checks supplement, but do not replace, the formal proofs.
-/

private def testA : EventId :=
  { replica := 1, seq := 1 }

private def testB : EventId :=
  { replica := 2, seq := 1 }

private def testC : EventId :=
  { replica := 3, seq := 1 }

-- Normalization removes repeated IDs.
#guard (normalizeVersion [testA, testA, testB]).length == 2

-- Normalization preserves all distinct IDs.
#guard (normalizeVersion [testA, testA, testB]).contains testA
#guard (normalizeVersion [testA, testA, testB]).contains testB

-- Normalization does not introduce new IDs.
#guard !(normalizeVersion [testA, testA, testB]).contains testC

-- Normalization handles empty and all-duplicate inputs.
#guard (normalizeVersion ([] : List EventId)).isEmpty
#guard (normalizeVersion [testA, testA, testA]).length == 1

-- The executable causal closure now removes duplicate parents.
#guard (causalClosureIds ([] : EventGraph)
  [testA, testA, testB]).length == 2

-- Causal closure retains the represented events.
#guard (causalClosureIds ([] : EventGraph)
  [testA, testA, testB]).contains testA

#guard (causalClosureIds ([] : EventGraph)
  [testA, testA, testB]).contains testB

-- Empty graphs should schedule and replay successfully.
#guard (topologicalEvents ([] : EventGraph)).isSome
#guard (replayEgWalkerState ([] : EventGraph)).isSome
#guard (replayEgWalkerTagged ([] : EventGraph)).isSome

end EgWalker
