import EgWalker.CausalTransitions
import EgWalker.InsertionIntegration

namespace EgWalker

/-!
# Basic executable Eg-walker replay

Replay operations topologically. Before each event, retreat and advance the
prepare state until it describes the event's original causal parent version.
Then integrate the new event into the shared CRDT record list. Effect state is
monotonic with respect to events already integrated (deletions remain deleted).

Malformed causal graphs and invalid positional operations return `none`.
The critical-version optimization is a separate executable in `Optimized.lean`
(proved equal to this one in `Proofs/Optimization/OptimizedEquiv.lean`).
-/

/-- Interpreter state while traversing the causally sorted event graph. -/
structure ReplayContext where
  merge : MergeState
  applied : EventGraph
  prepareVersion : List EventId
  deriving Repr

/-- No operations are applied or visible at the start of replay. -/
def emptyReplayContext : ReplayContext :=
  { merge := emptyMergeState, applied := [], prepareVersion := [] }

/-- Interpret the next event in the context of its causal parents. -/
def replayOneEvent (graph : EventGraph) (ctx : ReplayContext)
    (next : Event) : Option ReplayContext := do
  let parentVersion := parentVersionIds graph next
  let prepared <- prepareForEvent ctx.merge graph ctx.applied
    ctx.prepareVersion next
  let merged <- applyNewEvent prepared next
  return {
    merge := merged
    applied := ctx.applied ++ [next]
    prepareVersion := next.id :: parentVersion
  }

/-- Return all internal states, or `none` for invalid inputs. -/
def replayEgWalkerState (graph : EventGraph) : Option MergeState := do
  let schedule <- topologicalEvents graph
  let result <- schedule.foldlM (fun ctx event => replayOneEvent graph ctx event)
    emptyReplayContext
  return result.merge

/-- The executable merged, identity-tagged document. -/
def replayEgWalkerTagged (graph : EventGraph) : Option (List (EventId × Char)) :=
  (replayEgWalkerState graph).map (fun state => effectTaggedDocument state.items)

/-- The executable merged plain-text document. -/
def replayEgWalker (graph : EventGraph) : Option Document :=
  (replayEgWalkerState graph).map (fun state => effectText state.items)

/-- A single author's ordinary edits. -/
def sequentialExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'c' }
  , { id := { replica := 1, seq := 1 },
      parents := [{ replica := 1, seq := 0 }], op := .insert 1 'a' }
  , { id := { replica := 1, seq := 2 },
      parents := [{ replica := 1, seq := 1 }], op := .insert 2 't' }
  , { id := { replica := 1, seq := 3 },
      parents := [{ replica := 1, seq := 2 }], op := .delete 1 } ]

/-- Two people concurrently insert at the start of an empty document. -/
def concurrentExample : EventGraph :=
  [ { id := { replica := 2, seq := 0 }, parents := [], op := .insert 0 'B' }
  , { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'A' } ]

/-- A concurrent insertion must not change the target of another person's delete. -/
def concurrentDeletionExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'A' }
  , { id := { replica := 2, seq := 0 },
      parents := [{ replica := 1, seq := 0 }], op := .insert 0 'X' }
  , { id := { replica := 1, seq := 1 },
      parents := [{ replica := 1, seq := 0 }], op := .delete 0 } ]

#eval replayEgWalker sequentialExample
#eval replayEgWalker concurrentExample
#eval replayEgWalker concurrentDeletionExample

end EgWalker

namespace EgWalker

/-- Invalid insertion positions return none instead of creating events. -/
def invalidIndexExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 }, parents := [], op := .insert 3 'Z' } ]

/-- A malformed graph with an unknown causal parent. -/
def missingParentExample : EventGraph :=
  [ { id := { replica := 1, seq := 1 },
      parents := [{ replica := 1, seq := 0 }], op := .insert 0 'Z' } ]

/-- Two concurrent deletions of the same insertion must remove it once. -/
def doubleDeleteExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'A' }
  , { id := { replica := 1, seq := 1 },
      parents := [{ replica := 1, seq := 0 }], op := .delete 0 }
  , { id := { replica := 2, seq := 0 },
      parents := [{ replica := 1, seq := 0 }], op := .delete 0 } ]

#eval replayEgWalker invalidIndexExample
#eval replayEgWalker missingParentExample
#eval replayEgWalker doubleDeleteExample

end EgWalker

namespace EgWalker

/-!
# Executable regression fixtures

These checks evaluate the replay function on alternative event-list orders.
A correct CRDT merge must not depend on how a causally valid event graph was
listed in the input file. They are runtime examples, not formal proofs.
-/

/-- The same concurrent events with the original list order reversed. -/
def concurrentExampleReversed : EventGraph := concurrentExample.reverse

/-- A document containing concurrent insertion and deletion events in reverse order. -/
def concurrentDeletionExampleReversed : EventGraph :=
  concurrentDeletionExample.reverse

/-- An identical insertion ID reused for distinct events must be rejected. -/
def repeatedIdExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'A' }
  , { id := { replica := 1, seq := 0 }, parents := [], op := .insert 0 'B' } ]

/-- A cyclic event graph must be rejected by causal scheduling. -/
def cyclicExample : EventGraph :=
  [ { id := { replica := 1, seq := 0 },
      parents := [{ replica := 2, seq := 0 }], op := .insert 0 'A' }
  , { id := { replica := 2, seq := 0 },
      parents := [{ replica := 1, seq := 0 }], op := .insert 0 'B' } ]

#eval replayEgWalker concurrentExample == replayEgWalker concurrentExampleReversed
#eval replayEgWalker concurrentDeletionExample ==
  replayEgWalker concurrentDeletionExampleReversed
#eval replayEgWalker repeatedIdExample
#eval replayEgWalker cyclicExample

end EgWalker
