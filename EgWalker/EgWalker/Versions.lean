
import EgWalker.EventGraph

namespace EgWalker

/--
A frontier identifies the causally latest events in a document version.

The full version consists of these events and their ancestors.
-/
abbrev Frontier := List EventId

/--
An event belongs to a version if it is either:
1. Directly in the frontier, or
2. A causal ancestor of a frontier event.
-/
def InVersion (graph : EventGraph)
    (frontier : Frontier) (id : EventId) : Prop :=
  id ∈ frontier ∨
    ∃ tip ∈ frontier, HappensBefore graph id tip

/--
Every event in a frontier must exist in the event graph.
-/
def FrontierExists (graph : EventGraph)
    (frontier : Frontier) : Prop :=
  ∀ id ∈ frontier,
    ∃ event ∈ graph, event.id = id

/--
No two distinct frontier events may causally precede each other.

A frontier should only contain the maximal events of its version.
-/
def FrontierMaximal (graph : EventGraph)
    (frontier : Frontier) : Prop :=
  ∀ a ∈ frontier,
    ∀ b ∈ frontier,
      a ≠ b → ¬ HappensBefore graph a b

/--
A valid frontier contains existing, distinct, causally maximal events.
-/
def ValidFrontier (graph : EventGraph)
    (frontier : Frontier) : Prop :=
  frontier.Nodup ∧
  FrontierExists graph frontier ∧
  FrontierMaximal graph frontier

/--
A version contains all causal predecessors of its events.

This property is called causal closure.
-/
def CausallyClosed (graph : EventGraph)
    (frontier : Frontier) : Prop :=
  ∀ a b : EventId,
    InVersion graph frontier b →
    HappensBefore graph a b →
    InVersion graph frontier a

end EgWalker
