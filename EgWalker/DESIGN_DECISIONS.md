# Design decisions

## Document model

Documents are sequences of Lean `Char` values. Insertions and deletions
operate on individual characters at positions relative to the author's
document version.

This representation simplifies the specification and isolates the
correctness of concurrent editing from production-level text storage.

## Event graphs

Each editing event has a unique `(replica, seq)` identifier, an editing
operation, and a list of causal parents.

The event graph is represented as a list of events. Structural validity
requires unique identifiers, existing parents, and acyclicity.

The executable uses a deterministic topological scheduler, selecting the
ready event with the smallest identifier. Traversal-order independence
and input-permutation independence are established separately.

## Internal state

The merge state uses a list of records containing character identifiers,
values, prepare counts, effect visibility, and insertion-order metadata.

Prepare counts distinguish absent, visible, and deleted characters,
including characters subject to multiple concurrent deletions.

Effect visibility tracks the merged document independently of the
retreat and advance operations used to reconstruct historical versions.

Lists were chosen over B-trees and run-length representations to simplify
reasoning about state transitions and invariants.

## Insertion ordering

The insertion scan follows the YjsMod/Fugue-style ordering rule used by
the authors' reference implementation.

The proof establishes a correspondence between the executable insertion
scan and the traversal of a Fugue tree.

Reference comparisons provide additional testing evidence; they are
not a proof of equivalence to the reference implementation.

## Specification

The strong list specification is expressed independently of a particular
replay implementation.

Documents retain character identifiers so that correctness can distinguish
different insertions of the same character.

The executable returns an optional result. A total wrapper is used for
the specification, with a separate theorem establishing that valid event
graphs replay successfully.

## Verification strategy

Verification proceeds in two stages:

1. Establish correctness of the basic executable replay.
2. Establish equivalence between optimized executables and basic replay,
   transferring the strong list specification to the optimized variants.

State equality is used where possible. For tombstone clearing, document
equality is required because insertion metadata can change.

## Critical versions

The clearing predicate requires both coverage of the processed prefix by
the current prepare version and inclusion of that prefix in every later
event's causal past.

A machine-checked counterexample demonstrates why the future condition
alone is insufficient for this representation.

## Scope

The formalization prioritizes semantic correctness over production
performance. It does not verify network protocols, production B-tree
implementations, run-length encoding, or asymptotic performance.

See [README.md](README.md) for theorems and limitations, and
[PROOF_ARCHITECTURE.md](PROOF_ARCHITECTURE.md) for the mathematical
structure of the verification.
