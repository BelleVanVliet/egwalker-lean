import EgWalker.Proofs.Interleaving.BackwardTyping

/-!
# Contiguity is not implied by non-interleaving

A kernel-checked example. Non-interleaving
(`concurrent_typed_passages_nonInterleaved`) says that the characters of two
concurrent passages are not interleaved *with each other*. It does not say a
passage stays contiguous, because a later edit may insert inside it.

`contigExample`:
* replica 1 types the passage `a b` (forward typing);
* replica 2 concurrently types `p q`;
* replica 1 then inserts `x` between `a` and `b`.

Then the passages `[a, b]` and `[p, q]` are both typed (`contig_passages_typed`).
The final document is `a x b p q` (`contig_document`). The passages are not
interleaved, but `[a, b]` is not contiguous: `x` lies between `a` and `b`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def contigA : Event := { id := ⟨1, 0⟩, parents := [], op := .insert 0 'a' }
def contigB : Event := { id := ⟨1, 1⟩, parents := [⟨1, 0⟩], op := .insert 1 'b' }
def contigP : Event := { id := ⟨2, 0⟩, parents := [], op := .insert 0 'p' }
def contigQ : Event := { id := ⟨2, 1⟩, parents := [⟨2, 0⟩], op := .insert 1 'q' }
def contigX : Event := { id := ⟨1, 2⟩, parents := [⟨1, 1⟩], op := .insert 1 'x' }

def contigExample : EventGraph := [contigA, contigB, contigP, contigQ, contigX]

theorem contig_passages_typed : TypedPassage [contigA, contigB] ∧ TypedPassage [contigP, contigQ] :=
  ⟨⟨rfl, ⟨0, 'a', 'b', rfl, Or.inl rfl⟩, ⟨1, 'b', rfl⟩⟩,
   ⟨rfl, ⟨0, 'p', 'q', rfl, Or.inl rfl⟩, ⟨1, 'q', rfl⟩⟩⟩

theorem contig_document :
    replayEgWalkerTagged contigExample =
      some [(contigA.id, 'a'), (contigX.id, 'x'), (contigB.id, 'b'), (contigP.id, 'p'),
        (contigQ.id, 'q')] := by decide

end EgWalker
