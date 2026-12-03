import EgWalker.ReplayEngine

namespace EgWalker

/-!
# Inspectable replay execution

The executable merges the event graph in a deterministic causal order. This
module exposes the intermediate states so mismatches with the authors'
reference can be localized to the first event where behavior diverges.
The trace is instrumentation, not part of the correctness specification.
-/

/-- A single replay step, showing the current author's causal view and the merged view. -/
structure ReplayTraceStep where
  eventId : EventId
  prepareBefore : List (EventId × Char)
  prepareAfter : List (EventId × Char)
  effectAfter : List (EventId × Char)
  deriving Repr

/-- Replay every event, retaining the state before/after each application. -/
def replayEgWalkerTrace (graph : EventGraph) : Option (List ReplayTraceStep) := do
  let schedule <- topologicalEvents graph
  let (_, backwards) <- schedule.foldlM (fun (acc : ReplayContext × List ReplayTraceStep) event => do
    let (ctx, steps) := acc
    let prepared <- prepareForEvent ctx.merge graph ctx.applied ctx.prepareVersion event
    let preparedView := prepareTaggedDocument prepared.items
    let merged <- applyNewEvent prepared event
    let newContext : ReplayContext :=
      { merge := merged
        applied := ctx.applied ++ [event]
        prepareVersion := event.id :: parentVersionIds graph event }
    let step : ReplayTraceStep :=
      { eventId := event.id
        prepareBefore := preparedView
        prepareAfter := prepareTaggedDocument merged.items
        effectAfter := effectTaggedDocument merged.items }
    return (newContext, step :: steps))
    (emptyReplayContext, ([] : List ReplayTraceStep))
  return backwards.reverse

end EgWalker
