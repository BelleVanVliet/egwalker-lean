
import EgWalker.Versions

namespace EgWalker

/--
A visible character is tagged with the ID of its insertion event.
Two identical characters can therefore have different identities.
-/
abbrev TaggedChar := EventId × Char

/-- A document retaining insertion identities. -/
abbrev TaggedDocument := List TaggedChar

/--
All events causally preceding e.

This is a mathematical definition, not an efficient traversal.
-/
noncomputable def eventsBefore
    (graph : EventGraph) (e : Event) : EventGraph := by
  classical
  exact graph.filter
    (fun x => decide (InVersion graph e.parents x.id))

/-- The history immediately after event e was generated. -/
noncomputable def localHistory
    (graph : EventGraph) (e : Event) : EventGraph :=
  e :: eventsBefore graph e

/-- An insertion event introduces the tagged element (id, c). -/
def Inserts
    (graph : EventGraph) (id : EventId) (c : Char) : Prop :=
  ∃ e ∈ graph, ∃ index : Nat,
    e.id = id ∧ e.op = .insert index c

/--
An event deletes a tagged element if that element occupied
the requested index in the event's causal parent version.
-/
def Deletes
    (replay : EventGraph → TaggedDocument)
    (graph : EventGraph)
    (id : EventId) (c : Char) : Prop :=
  ∃ e ∈ graph, ∃ index : Nat,
    e.op = .delete index ∧
    (replay (eventsBefore graph e))[index]? = some (id, c)

/-- Exactly the inserted, non-deleted elements must be visible. -/
def CorrectElements
    (replay : EventGraph → TaggedDocument)
    (history : EventGraph) (doc : TaggedDocument) : Prop :=
  ∀ id c,
    (id, c) ∈ doc ↔
      Inserts history id c ∧
      ¬ Deletes replay history id c

/-- Every pair of distinct insertion IDs is comparable. -/
def TotalOnInsertions
    (graph : EventGraph)
    (order : EventId → EventId → Prop) : Prop :=
  ∀ a b ca cb,
    Inserts graph a ca →
    Inserts graph b cb →
    a ≠ b →
    order a b ∨ order b a

/-- The list order is strict and transitive. -/
def ValidListOrder
    (graph : EventGraph)
    (order : EventId → EventId → Prop) : Prop :=
  (∀ a, ¬ order a a) ∧
  (∀ a b c, order a b → order b c → order a c) ∧
  TotalOnInsertions graph order

/--
The order of a visible document agrees with the global list order.
-/
def RespectsListOrder
    (order : EventId → EventId → Prop)
    (doc : TaggedDocument) : Prop :=
  ∀ (i j : Nat) (id₁ id₂ : EventId) (c₁ c₂ : Char),
    i < j →
    doc[i]? = some (id₁, c₁) →
    doc[j]? = some (id₂, c₂) →
    order id₁ id₂

/-- The author's insertion appears at the requested index. -/
def CorrectInsertionPosition
    (e : Event) (doc : TaggedDocument) : Prop :=
  ∀ index c,
    e.op = .insert index c →
    doc[index]? = some (e.id, c)

/--
All operation indices must be valid in the author's causal
parent version, as required by the paper's graph validity definition.
-/
def ValidIndices
    (replay : EventGraph → TaggedDocument)
    (graph : EventGraph) : Prop :=
  ∀ e ∈ graph,
    match e.op with
    | .insert index _ =>
        index ≤ (replay (eventsBefore graph e)).length
    | .delete index =>
        index < (replay (eventsBefore graph e)).length

/--
The complete graph-validity condition (cf. Eg-walker paper, Appendix C.1):
structural validity plus valid edit positions in the causal parent version.

`replay` is a parameter because operation-position validity depends on the
semantics of the document reconstructed from each event's causal ancestors.
This is a specification, not an executable check. For the executable replay,
`egWalkerReplay_valid_iff_succeeds` (`Proofs/Correctness.lean`) shows that on a
structurally valid graph it holds exactly when replay succeeds.
-/
def ValidEventGraph
    (replay : EventGraph → TaggedDocument)
    (graph : EventGraph) : Prop :=
  StructurallyValid graph ∧ ValidIndices replay graph

/--
A replay algorithm satisfies the proposed strong list specification
when one global list order works for every local document version.
-/
def StrongListSpec
    (replay : EventGraph → TaggedDocument) : Prop :=
  ∀ graph : EventGraph,
    ValidEventGraph replay graph →
    ∃ order : EventId → EventId → Prop,
      ValidListOrder graph order ∧
      ∀ e ∈ graph,
        let history := localHistory graph e
        let doc := replay history
        CorrectElements replay history doc ∧
        RespectsListOrder order doc ∧
        CorrectInsertionPosition e doc

end EgWalker
