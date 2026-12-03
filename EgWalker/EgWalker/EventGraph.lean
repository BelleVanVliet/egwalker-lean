
import EgWalker.Operations

namespace EgWalker

/-- Uniquely identifies an event within a distributed editing history. -/
structure EventId where
  replica : Nat
  seq : Nat
  deriving DecidableEq, BEq, Hashable, Repr

/-- An editing event, including its causal dependencies. -/
structure Event where
  id : EventId
  parents : List EventId
  op : EditOp
  deriving Repr

/-- An event graph represented as a collection of events. -/
abbrev EventGraph := List Event

/-- Look up an event by its identifier. -/
def findEvent (graph : EventGraph) (id : EventId) : Option Event :=
  graph.find? (fun event => event.id == id)

/--
An event is an immediate causal predecessor of another event
if its ID appears in the other event's parent list.
-/
def DirectParent (graph : EventGraph)
    (parent child : EventId) : Prop :=
  ∃ event ∈ graph,
    event.id = child ∧ parent ∈ event.parents

/--
The transitive closure of the direct-parent relationship.

HappensBefore a b means a causally precedes b.
-/
inductive HappensBefore (graph : EventGraph) :
    EventId → EventId → Prop where
  | direct {a b : EventId} :
      DirectParent graph a b →
      HappensBefore graph a b
  | trans {a b c : EventId} :
      HappensBefore graph a b →
      HappensBefore graph b c →
      HappensBefore graph a c

/--
Two events are concurrent if neither causally precedes the other.
-/
def Concurrent (graph : EventGraph)
    (a b : EventId) : Prop :=
  a ≠ b ∧
  ¬ HappensBefore graph a b ∧
  ¬ HappensBefore graph b a

/-- All event identifiers in the graph are unique. -/
def UniqueIds (graph : EventGraph) : Prop :=
  (graph.map Event.id).Nodup

/-- Every parent reference points to an existing event. -/
def ValidParents (graph : EventGraph) : Prop :=
  ∀ event ∈ graph,
    ∀ parent ∈ event.parents,
      ∃ parentEvent ∈ graph, parentEvent.id = parent

/-- The event graph contains no causal cycles. -/
def Acyclic (graph : EventGraph) : Prop :=
  ∀ event ∈ graph,
    ¬ HappensBefore graph event.id event.id

/--
Structural conditions for an event graph: unique IDs, existing parents,
and absence of causal cycles.

This is NOT the paper's complete graph-validity predicate: the paper also
requires operation indices to be valid in each event's causal parent version.
That fourth condition is expressed as `ValidEventGraph` in StrongListSpec.lean,
where document-version replay is available without introducing a cyclic import.
-/
def StructurallyValid (graph : EventGraph) : Prop :=
  UniqueIds graph ∧
  ValidParents graph ∧
  Acyclic graph

end EgWalker
