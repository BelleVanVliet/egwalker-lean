import EgWalker.Executable

namespace EgWalker

/-!
# Executable causal scheduling

These functions calculate a deterministic topological event traversal and the
prepare-version transitions required before each new event. They do not select
a concurrent insertion position; that is the separate sequence CRDT concern.
-/

/-- A stable order for selecting among concurrently ready events.
This is a scheduling choice, NOT the order of characters in the document. -/
def eventIdLess (a b : EventId) : Bool :=
  if a.replica == b.replica then a.seq < b.seq
  else a.replica < b.replica

/-- An event is schedulable after all its causal parents have been visited. -/
def readyAfter (done : List Event) (event : Event) : Bool :=
  !(done.any (fun previous => previous.id == event.id)) &&
    event.parents.all (fun parent => done.any (fun previous => previous.id == parent))

/-- Pick the least ready event, independently of input graph list order. -/
def nextReadyEvent (graph done : EventGraph) : Option Event :=
  graph.foldl (fun candidate event =>
    if readyAfter done event then
      match candidate with
      | none => some event
      | some old => if eventIdLess event.id old.id then some event else candidate
    else candidate) none

/--
Topologically order every event. Return `none` for a cycle, a missing parent,
or a repeated event ID. The finite `graph.length` bound ensures termination.
-/
def topologicalEvents (graph : EventGraph) : Option EventGraph := do
  let result <- (List.range graph.length).foldlM (fun done _ => do
    let event <- nextReadyEvent graph done
    return event :: done) ([] : EventGraph)
  return result.reverse

/-- IDs in the causal parent version of an event, computed without classical logic. -/
def parentVersionIds (graph : EventGraph) (event : Event) : List EventId :=
  causalClosureIds graph event.parents

/--
The events to retreat when moving from `oldVersion` to `newVersion`.
The input `applied` is topologically ordered; reversing it retreats children
before their causal parents.
-/
def eventsToRetreat (applied : EventGraph)
    (oldVersion newVersion : List EventId) : EventGraph :=
  (applied.filter (fun event =>
    oldVersion.contains event.id && !(newVersion.contains event.id))).reverse

/--
The events to advance when moving to a new causal parent version.
The input order guarantees parents are advanced before their children.
-/
def eventsToAdvance (applied : EventGraph)
    (oldVersion newVersion : List EventId) : EventGraph :=
  applied.filter (fun event =>
    newVersion.contains event.id && !(oldVersion.contains event.id))

/-- A simple causal chain, stored out of order to exercise topological sorting. -/
def scheduleExample : EventGraph :=
  [ { id := { replica := 1, seq := 3 },
      parents := [{ replica := 1, seq := 2 }], op := .delete 0 },
    { id := { replica := 1, seq := 1 },
      parents := [], op := .insert 0 'A' },
    { id := { replica := 1, seq := 2 },
      parents := [{ replica := 1, seq := 1 }], op := .insert 1 'B' } ]

#eval (topologicalEvents scheduleExample).map (fun events => events.map Event.id)

end EgWalker
