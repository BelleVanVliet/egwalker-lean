import EgWalker.ReplayEngine

namespace EgWalker

/-!
# Executable version checkout

The main replay engine computes a merged snapshot of a complete, finite event
history. A collaborative editor must also be able to reconstruct the snapshot
of an earlier causal version, represented by its frontier of event IDs.

This module derives a causally closed subgraph from the requested frontier and
runs exactly the same prepare/effect replay over that subgraph. It is a basic,
from-scratch checkout; the incremental critical-version optimizations are
separate future work.
-/

/-- Check whether every ID in the supplied frontier names an existing event. -/
def knownFrontierIds (graph : EventGraph) (frontier : Frontier) : Bool :=
  frontier.all (fun id => (findEvent graph id).isSome)

/-- The source events belonging to a version, in their original input order. -/
def eventsInCausalVersion (graph : EventGraph)
    (frontier : Frontier) : Option EventGraph := do
  if !(knownFrontierIds graph frontier) then
    none
  else
    let ids := causalClosureIds graph frontier
    some (graph.filter (fun event => ids.contains event.id))

/-- Reconstruct the internal state at a requested causal version. -/
def replayEgWalkerVersionState (graph : EventGraph)
    (frontier : Frontier) : Option MergeState := do
  -- Reject malformed source histories, even if the requested version does not
  -- happen to contain the malformed event. This keeps checkout's input contract
  -- consistent with the full-graph replay API.
  let _ <- topologicalEvents graph
  let history <- eventsInCausalVersion graph frontier
  replayEgWalkerState history

/-- Reconstruct the tagged characters visible at a causal frontier. -/
def replayEgWalkerVersionTagged (graph : EventGraph)
    (frontier : Frontier) : Option (List (EventId × Char)) := do
  let state <- replayEgWalkerVersionState graph frontier
  return effectTaggedDocument state.items

/-- Reconstruct the plain text visible at a causal frontier. -/
def replayEgWalkerVersion (graph : EventGraph)
    (frontier : Frontier) : Option Document := do
  let state <- replayEgWalkerVersionState graph frontier
  return effectText state.items

/-- Return the final event frontier of a well-founded finite graph. -/
def latestFrontier (graph : EventGraph) : Option Frontier := do
  let events <- topologicalEvents graph
  return (events.filter (fun candidate =>
    !(events.any (fun later => later.parents.contains candidate.id)))).map Event.id

end EgWalker
