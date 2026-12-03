# Eg-walker in Lean 4: a verified collaborative text-editing algorithm

This project is a machine-checked formalization of **Eg-walker**, the
collaborative text-editing algorithm of Gentle and Kleppmann (EuroSys 2025),
in Lean 4. It contains an executable implementation of the merge algorithm and
proofs that the implementation satisfies the **strong list specification** of
Attiya et al. It also proves that several of the paper's optimizations
preserve the result, including **full tombstone clearing, repeated at every
critical version**, and it proves a non-interleaving property.

All theorems are checked by Lean 4.35.0. There is no `sorry`, no `admit` and
no custom axiom. `#print axioms` on every main theorem reports only Lean's
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

* [Background](#background)
* [What is formalized](#what-is-formalized)
* [Main theorems](#main-theorems)
* [Convergence, strong list specification and non-interleaving](#convergence-strong-list-specification-and-non-interleaving)
* [Verified optimizations](#verified-optimizations)
* [Design decisions](#design-decisions)
* [Scope and limitations](#scope-and-limitations)
* [Building, running and checking](#building-running-and-checking)
* [Command-line tool: merging your own event graph](#command-line-tool-merging-your-own-event-graph)
* [Repository layout](#repository-layout)
* [References](#references)

## Background

### Why collaborative editing correctness matters

In a collaborative editor (Google Docs, a shared code editor, a local-first
notes app), several people edit one document at the same time, often while
offline. Each replica applies its own edits immediately and exchanges them with
the others later. The merge algorithm must then integrate *concurrent* edits,
that is, edits made without knowledge of each other. Every replica must end
with the same text, and that text must respect what each user did: the
characters a user inserted appear where they were typed, and deleted
characters stay deleted. Merge bugs silently corrupt user data, and they
appear only under rare interleavings of concurrent edits, so testing finds
them poorly. This makes the problem a good target for formal verification.

### What Eg-walker does

Eg-walker stores the editing history as an **event graph**. Each event is one
original operation, *insert character `c` at index `i`* or *delete the
character at index `i`*, together with the IDs of the events its author had
already seen (its causal parents). The index refers to the document *as the
author saw it*. To compute the merged document, Eg-walker replays the events in
a topological order. For each event, it

1. **retreats and advances** a temporary *prepare* state to the event's parent
   version, which reconstructs the author's view of the document;
2. interprets the operation's index in that view, so that it identifies an
   exact character or gap; and
3. applies the operation to the *effect* state, the merged document. A
   concurrent insertion at the same position is placed by a CRDT-style scan
   (the YjsMod/Fugue rule).

Because the temporary state is needed only while concurrent branches are
merged, Eg-walker discards it at **critical versions**, points that every later
event has entirely in its causal past. In the paper this makes the algorithm
about as fast as plain operational transformation on mostly sequential
histories, while it keeps CRDT-style correctness under concurrency.

### Why concurrency makes verification hard

Under concurrency the meaning of "index 3" depends on which events its author
had seen. Retreating and advancing must reconstruct exactly that version.
Concurrent insertions must be ordered the same way on every replica,
whatever the delivery order. The optimizations discard or compress state, so
the optimized algorithm has *different internal state* from the basic one. For
full tombstone clearing, the record lists really do differ (there is a
machine-checked counterexample). Only the visible document is preserved, and
proving that requires a simulation up to metadata.

## What is formalized

| Layer | Lean files | Content |
| --- | --- | --- |
| Model | `EgWalker/Operations.lean`, `EventGraph.lean`, `Versions.lean` | Operations on `Char` documents; events with `(replica, seq)` IDs and explicit parent lists; structural validity (unique IDs, existing parents, acyclic); causal versions. |
| Specification | `EgWalker/StrongListSpec.lean` | Attiya et al.'s strong list specification, stated for any replay function `EventGraph → TaggedDocument`. |
| Executable algorithm | `EgWalker/ReplaySchedule.lean`, `CausalTransitions.lean`, `PrepareEffect.lean`, `InsertionIntegration.lean`, `ReplayEngine.lean` | The basic Eg-walker replay: deterministic topological schedule, retreat/advance, prepare/effect records, insertion scan. |
| Executable optimizations | `EgWalker/Optimized.lean`, `FastReplay.lean`, `Tombstones.lean` | History clearing at critical versions, memoized causal closure, tombstone-run compression, full tombstone clearing (once or repeatedly). |
| Proofs | `EgWalker/Proofs/` (101 modules in directories by proof step; entry point `EgWalker/Proofs.lean`) | Correctness of the basic algorithm, optimization equivalence, non-interleaving. Every optimization equivalence is an instance of one simulation theorem (`lockstep`, `Proofs/Simulation/`). Map: [`PROOF_ARCHITECTURE.md`](PROOF_ARCHITECTURE.md). |
| Testing (not proof) | `Main.lean`, `validation/` | Regression suite, randomized checks, byte-for-byte comparison with the authors' TypeScript reference implementation. |

The main theorems are about the **executable** functions (`replayEgWalkerState`,
`replayOptState`, `replayRepeatedClearing`, …), not about an abstract model of
them. The functions run with `lake exe egwalker`.

## Main theorems

All names are in namespace `EgWalker`. File paths are relative to
`EgWalker/Proofs/`.

### Basic algorithm

| Theorem | File | Statement |
| --- | --- | --- |
| `egWalker_satisfies_strong_list_spec` | [`Correctness.lean`](EgWalker/Proofs/Correctness.lean) | `StrongListSpec egWalkerReplay`, where `egWalkerReplay := egWalkerReplayTotal` is the executable replay (with `[]` on failure). **The main theorem.** |
| `egWalkerReplay_valid_iff_succeeds` | [`Correctness.lean`](EgWalker/Proofs/Correctness.lean) | On a structurally valid graph, `ValidEventGraph egWalkerReplay X` holds iff the executable replay succeeds. So the `[]` default never matters for the specification. |
| `merged_document_correct`, `merged_document_correct_of_perm` | [`MergedDocument.lean`](EgWalker/Proofs/Spec/MergedDocument.lean) | **The merged document.** The specification constrains the document after each event; this corollary covers the merge output of a whole graph (several concurrent heads allowed). If `G` is structurally valid and `replayEgWalkerTagged G = some doc`, then `doc` has exactly the inserted, not-deleted elements of `G`, and one strict total order on `G`'s insertions is respected by `doc` and by every event's local document. The `_of_perm` form allows the events in any list order (`G.Perm H`, replaying `H`). |
| `walkInvariant_of_replay` | [`ReplayWalkInvariant.lean`](EgWalker/Proofs/WalkInvariant/ReplayWalkInvariant.lean) | Every successful replay maintains `WalkInvariant`: the prepare counts match the current prepare version. |
| `prepare_succeeds`, `prepare_reconstruction` | [`ReplaySuccess.lean`](EgWalker/Proofs/WalkInvariant/ReplaySuccess.lean), [`RestrictionLaw.lean`](EgWalker/Proofs/Spec/RestrictionLaw.lean) | Retreat/advance never fails, and the prepare state is the author's document. |
| `insertionTraversalStep_holds` | [`InsertionTraversal.lean`](EgWalker/Proofs/Fugue/InsertionTraversal.lean) | The insertion scan inserts each new record at its position in the in-order traversal of the Fugue tree. |
| `order_independence`, `restrictionLaw_holds` | [`OrderIndependence.lean`](EgWalker/Proofs/Reorder/OrderIndependence.lean), [`Correctness.lean`](EgWalker/Proofs/Correctness.lean) | Replaying in any topological order gives the same record list; local replays are restrictions of the global one. |
| `replay_input_permutation`, `replayEgWalkerState_perm` | [`InputPermutation.lean`](EgWalker/Proofs/Reorder/InputPermutation.lean) | **Input-permutation independence**: if `G.Perm H` then `replayEgWalkerTagged G = replayEgWalkerTagged H` (indeed the whole merge state is equal), including identical failure. No validity hypothesis. Transferred to every optimized executable (`replay{Opt,OptFast,OptMemo,Fast}State_input_permutation`, `replay{CompressedOnline,FullClearing,RepeatedClearing}_input_permutation`). |

### Optimizations

| Theorem | File | Statement |
| --- | --- | --- |
| `optimized_replay_eq` | [`OptimizedEquiv.lean`](EgWalker/Proofs/Optimization/OptimizedEquiv.lean) | History clearing at critical versions: `replayOptState G = replayEgWalkerState G` for **every** `G`. |
| `optimized_memo_eq` | [`OptimizedFast.lean`](EgWalker/Proofs/Optimization/OptimizedFast.lean) | The efficient variant (cheap critical-version test, memoized parent versions) equals basic replay on structurally valid graphs. |
| `fast_replay_eq` | [`FastReplayEquiv.lean`](EgWalker/Proofs/Optimization/FastReplayEquiv.lean) | Memoized causal closure (`replayFastState`) equals basic replay on structurally valid graphs. |
| `partial_replay` | [`PartialReplay.lean`](EgWalker/Proofs/Optimization/PartialReplay.lean) | Resuming from a checkpoint after any topological prefix gives the full document. |
| `compressed_document_eq_of_critical`, `online_document_eq` | [`TombstoneCompressionReplay.lean`](EgWalker/Proofs/Tombstone/TombstoneCompressionReplay.lean), [`TombstoneOnline.lean`](EgWalker/Proofs/Tombstone/TombstoneOnline.lean) | Tombstone-run compression, at one critical version or after every one, preserves the document. |
| `cleared_document_eq'` | [`FullClearing.lean`](EgWalker/Proofs/Clearing/FullClearing.lean) | **Full tombstone clearing** at a critical version computes the basic replay's document, including failure. Concurrent insertions and deletions after the clearing point are unrestricted. |
| `fullClearing_document_eq` | [`FullClearingSpec.lean`](EgWalker/Proofs/Clearing/FullClearingSpec.lean) | The executable `replayFullClearing` (clears at the last critical version) equals the basic document on every structurally valid graph. |
| `repeatedClearing_document_eq` | [`RepeatedFullClearing.lean`](EgWalker/Proofs/Clearing/RepeatedFullClearing.lean) | **Repeated full clearing**: `replayRepeatedClearing`, which drops every tombstone after *every* critical version, equals the basic document on every structurally valid graph, including failure. |
| `strongListSpec_of_agree` | [`SpecTransfer.lean`](EgWalker/Proofs/Spec/SpecTransfer.lean) | Two replays that agree on structurally valid graphs satisfy `StrongListSpec` together. |
| `egWalker{Opt,Fast,OptMemo,Online,FullClearing,RepeatedClearing}_satisfies_strong_list_spec` | the end of each optimization module (`OptimizedEquiv`, `OptimizedFast`, `FastReplayEquiv`, `TombstoneOnline`, `FullClearingSpec`, `RepeatedFullClearing`) | Every optimized executable satisfies `StrongListSpec`, by `strongListSpec_of_agree` (via `strongListSpec_of_tagged_eq`, `Correctness.lean`). |
| `lockstep` | [`Lockstep.lean`](EgWalker/Proofs/Simulation/Lockstep.lean) | The generic simulation theorem behind every optimization proof: a one-step `Option.Rel` simulation extends to the whole fold (both fail, or both succeed with related results). |

### Non-interleaving

| Theorem | File | Statement |
| --- | --- | --- |
| `concurrent_typed_passages_nonInterleaved` | [`BackwardTyping.lean`](EgWalker/Proofs/Interleaving/BackwardTyping.lean) | Two *typed passages* whose first characters are concurrent are not interleaved, in the global record order or in the visible document. |

### Counterexamples (kernel-checked)

| Name | File | Shows |
| --- | --- | --- |
| `tomb_states_differ`, `fullExample_states_differ`, `multiClearExample_states_differ` | `TombstoneCounterexample.lean`, `FullClearingSpec.lean`, `RepeatedFullClearing.lean` | Full clearing does **not** preserve the record list (right parents change), even though the documents agree. So document equality is the strongest possible statement. |
| `clearFail_cleared_fails` | `InsertSequentialClearing.lean` | Clearing at a point where only the "future" half of criticality holds fails, although the basic replay succeeds. Both halves of `criticalAfter` are needed. |
| `contig_document` | `ContiguityCounterexample.lean` | A typed passage need not remain contiguous, so non-interleaving cannot be strengthened to contiguity. |

[`validation/AxiomCheck.lean`](validation/AxiomCheck.lean) prints the axioms of
all these theorems and of the key intermediate results.

## Convergence, strong list specification and non-interleaving

These three properties are often confused. They form a hierarchy of strength.

**Convergence** says that replicas which have received the same set of events
show the same document. In this model the document is computed by a function
of the event graph, `replayEgWalker`, so replicas that run it on the same
graph agree by construction. The interesting part is that the result does not
depend on which topological order the events are replayed in:
`order_independence` proves this for the record list. Separately, the result
does not depend on the order of the *input list* either:
`replay_input_permutation` proves that two lists containing the same events
(`G.Perm H`) replay to the same tagged document, or both fail. This matters
because `EventGraph` is a `List Event`, and replicas receive events in
different network orders.

Four different guarantees should be kept apart:

1. **Strong list correctness** (`egWalker_satisfies_strong_list_spec`): the
   output of one run satisfies the specification.
2. **Traversal-order independence** (`order_independence`): for one fixed
   input list, every topological traversal gives the same record list.
3. **Input-permutation independence** (`replay_input_permutation`): permuting
   the input list does not change the output (the executable's own scheduler
   is used on both sides).
4. **Network-level strong eventual consistency**: replicas that have
   *delivered* the same set of events show the same document. (2) and (3)
   are the algorithmic core of this, but no network, delivery or
   deduplication protocol is modeled or verified.
Convergence alone allows nonsensical results, for example always returning
the empty document.

**The strong list specification** (Attiya et al., `StrongListSpec`) is much
stronger. For every valid event graph there must be **one global strict total
order** on all inserted characters such that, for **every** event `e`, the
document of `e`'s local history (the events `e`'s author had seen, plus `e`):

* contains exactly the inserted and not-deleted characters
  (`CorrectElements`); deletions are interpreted at the index the author saw;
* lists them in the global order (`RespectsListOrder`); and
* places `e`'s own insertion at the index the author requested
  (`CorrectInsertionPosition`).

So all replicas agree on one consistent ordering of the characters, every
intermediate state any user saw is consistent with it, and every operation has
the effect its author intended. The specification does not say *where*
concurrent insertions go relative to each other, only that the choice is
consistent.

**Non-interleaving** constrains that choice. If two users concurrently type
the words "Alice" and "Bob" at the same position, an algorithm can satisfy the
strong list specification and still produce "AlBiocbe". Non-interleaving
forbids this: the characters of one passage must all come before or all after
those of the other. It is a separate property, not implied by the strong list
specification. The Fugue paper shows that it is subtle and must be stated
carefully; it defines forward and backward non-interleaving. This project proves it for *typed passages*:
chains of insertions where each character's only parent is the previous one
and it is inserted directly after it (typing forward) or directly before it
(typing backward). The two passages' first characters must be concurrent; the
rest is unrestricted. Contiguity, which would forbid *other* characters
inside a passage, is false and refuted by `contig_document`.

## Verified optimizations

| Optimization | Executable | Guarantee | Assumption |
| --- | --- | --- | --- |
| History clearing at critical versions (retreat/advance planned only over events since the last critical version) | `replayOpt` | identical state | none (every graph) |
| Cheap critical-version test and memoized parent versions | `replayOptMemo` | identical state | structurally valid graph |
| Memoized causal closure | `replayFast` | identical state | structurally valid graph |
| Partial replay from a checkpoint | `partial_replay` | same document | checkpoint after a topological prefix |
| Tombstone-run compression (keep the first tombstone of each run), once or after every critical version | `replayCompressedAt`, `replayCompressedOnline` | state equals basic state minus the compressed records; same document | at a critical version (the online variant detects them itself) |
| **Full tombstone clearing** (drop every deleted record, as with the paper's placeholder) once | `replayClearedAt`, `replayFullClearing` | same visible document, including failure | at a critical version; concurrent edits afterwards unrestricted |
| **Repeated full tombstone clearing** after every critical version | `replayRepeatedClearing` | same visible document, including failure | structurally valid graph; concurrent edits unrestricted |

The full-clearing proof is the hardest part of the development. After
clearing, a new record may get a **different right parent** than in the basic
replay, so no state-equality or static-renaming argument works (the condition
called C1 in `PROOF_AUDIT.md` is false). The proof classifies the two right
parents of each new record as either both *far*, determined by the next old
record after the origin, or equal and *near*. It shows that the insertion scan's
comparisons agree within a class (`cls_cmp`, `scan_rel`). For repeated
clearing, the simulation relation is re-established at each new critical
version (`rclear_resetup`). Because the relation mentions only the basic
state's tombstones, earlier clearings need not be remembered. See
[`PROOF_ARCHITECTURE.md`](PROOF_ARCHITECTURE.md) §8–9.

## Design decisions

The full log is in [`DESIGN_DECISIONS.md`](DESIGN_DECISIONS.md). The most
important ones:

* **Documents of `Char`, event IDs `(replica, seq)`, explicit parent lists.**
  This is a concrete text-editing model close to the paper's.
* **List-based state.** The merge state is a list of records, each with a
  prepare count (0 = not yet inserted in the prepare version, 1 = visible,
  ≥ 2 = deleted), an effect flag, and Fugue metadata (`originLeft`,
  `rightParent`). This abstracts from B-trees and run-length encoding in
  favour of verifiability.
* **Follow the authors' reference implementation.** The insertion scan follows
  the active code path of the TypeScript reference (YjsMod/Fugue-style
  conditional right parent). It is validated byte for byte against it.
* **Two-stage verification.** First prove the basic algorithm against the
  specification, then prove each optimization equivalent to the basic
  algorithm (state equality where it holds, document equality for full
  clearing) and transfer the specification (`strongListSpec_of_agree`).
* **Total wrapper plus success theorem.** `StrongListSpec` takes a total
  function. The executable returns `Option`, so `egWalkerReplay` returns `[]` on
  failure, and `egWalkerReplay_valid_iff_succeeds` proves this default is never
  used on the graphs the specification covers.
* **Computable implementation, classical proofs.** The executables are
  computable. Specifications and proofs may use classical logic.

## Scope and limitations

What is **not** claimed:

* **Production data structures.** The paper's implementation uses B-trees,
  run-length encoding and a placeholder for unknown prefixes. None of these is
  modeled. Full tombstone clearing is proved for the list-based record model,
  which is the semantic content of the placeholder optimization, but not for
  the placeholder representation itself.
* **The production implementation.** The Lean executable is a faithful
  list-based model, validated against the authors' TypeScript reference. It is
  not a proof about the TypeScript, Rust (diamond-types) or any other
  production code.
* **Arbitrary non-interleaving.** Non-interleaving is proved only for typed
  forward/backward passages with concurrent first characters, not for
  arbitrary concurrent edits. Contiguity is false.
* **Network protocols.** Input-permutation independence
  (`replay_input_permutation`) is proved for the replay function, but event
  delivery, deduplication of retransmitted events and causal delivery between
  replicas are not modeled. Duplicated events make the input a different
  multiset; replay then rejects the repeated event ID (both orders fail alike).
* **Performance.** The list-based executable is strongly superlinear. The
  reference comparison therefore covers trace prefixes: C2 up to 1,999 events
  and A2 up to 4,010 events with the memoized-closure executable (proved equal
  to basic), and both basic and optimized directly up to 398 (C2) and 380 (A2)
  events. See [`validation/VALIDATION_README.md`](validation/VALIDATION_README.md).
* **Other algorithms.** No FugueMax equivalence or comparison with other list
  CRDTs is proved.

Randomized checks and the reference comparison are **testing evidence**. Only
the Lean theorems are proofs.

## Building, running and checking

Requirements: [elan](https://github.com/leanprover/elan). The toolchain is
pinned to `leanprover/lean4:v4.35.0` in `lean-toolchain` and elan installs it
automatically. There are no external Lake dependencies. Python 3 is needed for
the source checks; `node`/`npm` are needed only for the reference comparison.

```sh
# install elan, if needed
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
source ~/.elan/env

cd <project root>               # the directory containing lakefile.toml and this README
lean --version                  # Lean (version 4.35.0, ...)
lake build                      # library, all proofs, the regression runner `egwalker`
lake exe egwalker               # 27 regression checks; nonzero exit on failure
lake build egwalker-validate    # the command-line merge tool (see the next section)
sh examples/run_examples.sh     # runs the tool on the example graphs in examples/
lake env lean validation/AxiomCheck.lean    # axioms of the main theorems
sh verify_refactor.sh           # source checks + Python tests + build + regression
```

A full build from scratch takes one to a few minutes, depending on the machine
(about 35 seconds on an Apple-silicon laptop, plus about 1 minute for
`egwalker-validate`). `AxiomCheck.lean` prints the axioms of 101 theorems:
`[propext, Classical.choice, Quot.sound]` or a subset for every theorem, and
`[propext]` for the kernel-evaluated examples (`tomb_states_differ`,
`fullExample_*`, `multiClearExample_*`, `contig_document`, …).

Randomized differential checks (testing, not proof; each runs in about a
minute or two):

```sh
lake env lean --run validation/spec_check/SpecCheck.lean 3000 14
lake env lean --run validation/optimization/ClearingCheck.lean 400 14
lake env lean --run validation/optimization/FullClearingCheck.lean 300 14 7
lake env lean --run validation/optimization/RepeatedClearingCheck.lean 300 14 7
lake env lean --run validation/optimization/NonInterleavingCheck.lean 1000
```

Comparison with the authors' reference implementation (needs `node`; the first
run installs the reference's npm dependencies):

```sh
lake build egwalker-validate
python3 validation/native_validation.py --timeout 300 --caps 180,400 C2
python3 validation/native_validation.py --timeout 300 --modes fast --caps 2000 C2
```

The C2 and S1 traces are included (CC BY 4.0). The A1 and A2 traces have no
license statement upstream and are therefore **not distributed** with this
project, neither in its repository nor in the submission archive (see
[Third-party material](#third-party-material-and-licenses)).

**Limitation.** Out of the box, only the C2 (and S1) reference comparisons can
be re-run. The A1/A2 rows of `validation/VALIDATION_README.md` and
`validation/generated/native_results.json` are recorded results. To reproduce
the A2 rows, download the traces yourself from the paper's artifact; the
SHA-256 values are those of the files used for the recorded results. The
proofs, the regression suite, the examples and the C2 comparison do not use
A1/A2.

```sh
curl -fL -o validation/data/A1.json https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/A1.json
curl -fL -o validation/data/A2.json https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/A2.json
shasum -a 256 validation/data/A1.json validation/data/A2.json
# de81b07d1a15cd8f8be32ca5ae78d308969b37f29db688b1746cc0561333bf19  validation/data/A1.json
# d81efb97c3316c0b8d9555f26be2fcbe57e70f36b2e5fd38256e636a747bfba0  validation/data/A2.json
python3 validation/native_validation.py --timeout 300 --modes fast --caps 2000 A2
```

To build the submission archive from the committed tree:

```sh
sh make_submission.sh           # writes dist/EgWalker-submission.zip
```

## Command-line tool: merging your own event graph

`egwalker-validate` is the compiled command-line interface to the verified
merge. It reads an event graph from a JSON file **at run time**, runs the
chosen Lean executable on it and writes the merged document.

```sh
lake build egwalker-validate
.lake/build/bin/egwalker-validate basic examples/05_divergent_merge.json out.txt
cat out.txt            # Hello world!
```

Usage: `egwalker-validate MODE INPUT.json OUTPUT.txt`, where `MODE` selects the
executable (all are proved to give the basic replay's result; source:
`validation/native/ValidationDriver.lean`):

| Mode | Executable | Relation to the main theorem |
| --- | --- | --- |
| `basic` | `replayEgWalker` | the function `egWalker_satisfies_strong_list_spec` is about |
| `optmemo` | `replayOptMemo` (history clearing at critical versions, memoized versions) | same state on structurally valid graphs (`optimized_memo_eq`) |
| `fast` | `replayFast` (memoized causal closure; fastest) | same state on structurally valid graphs (`fast_replay_eq`) |
| `opt`, `optfast` | `replayOpt`, `replayOptFast` | same state (`optimized_replay_eq`, `optimized_fast_eq`); slow, for small inputs only |

**Input format.** A JSON object with an `events` array (other fields are
ignored). Each event has an ID `(replica, seq)`, the IDs of its causal
parents (the events its author had seen; their transitive closure is the
author's version), and one single-character operation whose `position` is an
index **in the author's version**:

```json
{ "events": [
  { "id": {"replica": 1, "seq": 0}, "parents": [], "type": "insert", "position": 0, "value": "A" },
  { "id": {"replica": 2, "seq": 0}, "parents": [{"replica": 1, "seq": 0}], "type": "insert", "position": 0, "value": "X" },
  { "id": {"replica": 1, "seq": 1}, "parents": [{"replica": 1, "seq": 0}], "type": "delete", "position": 0 }
] }
```

The events may be listed in **any order**; they need not be topologically
sorted (`replay_input_permutation`). For this input the output file contains
`X`: replica 1 deleted the `A` it saw, and replica 2's concurrent insertion
survives.

**Result.** Exit code 0: `OUTPUT.txt` holds the merged document (no trailing
newline). Exit code 1 with the message `replay (MODE) rejected the trace or
unknown mode`: the replay returned `none` (or `MODE` is misspelled) and
nothing is written. For a structurally valid graph (unique IDs, existing
parents, no cycle) replay fails exactly when some operation's index is out of
range in its author's version (`egWalkerReplay_valid_iff_succeeds`). Graphs
that are not structurally valid are rejected too: for duplicate IDs this is
proved (`uniqueIds_of_topologicalEvents`); for missing parents and cycles it is
tested (`lake exe egwalker`, `examples/`). Exit code 1 with an `uncaught
exception` message: the file is missing or is not JSON in this format. Exit
code 2: wrong number of arguments.

**Examples.** `examples/` contains ten event graphs with their expected
results in `examples/expected.txt`: sequential editing, concurrent insertions
at the same index, a deletion concurrent with an insertion, two concurrent
deletions of the same character, divergent histories followed by a merge
event, the same divergent history in a shuffled non-topological input order,
and four invalid graphs (missing parent, out-of-range index, cycle, duplicate
ID). `sh examples/run_examples.sh` checks all of them with the `basic`,
`optmemo` and `fast` modes (30 checks). `examples/generate_examples.py`
regenerates the files.

Larger inputs: `validation/prepare_trace.py` converts the paper's editing
traces into this format (see `validation/VALIDATION_README.md`). The
list-based executables are strongly superlinear, so inputs of a few thousand
events take seconds to minutes (`fast` mode is the fastest).

## Repository layout

```
./                            Lake project root (lakefile.toml, lean-toolchain)
  EgWalker/                   model, specification, executables
  EgWalker/Proofs/            proofs (entry point EgWalker/Proofs.lean)
    Basic/                    generic List, EventId and event-graph lemmas
    Simulation/               lockstep simulation of folds; the executables as folds
    Causal/                   causal closure, topological schedules, prefixes
    Replay/                   invariants of the executable replay
    WalkInvariant/            prepare state = author's version
    Spec/, Reorder/, Fugue/   restriction law, order independence, Fugue tree
    Correctness.lean          main theorem egWalker_satisfies_strong_list_spec
    Optimization/             history clearing, memoization, partial replay
    Tombstone/, Clearing/     post-critical facts, tombstone compression; full clearing (once, repeated)
    Interleaving/             non-interleaving of typed passages
  tools/refactor/             import-graph, module-splitting and declaration-fingerprint tools
  Main.lean                   regression runner (lake exe egwalker)
  examples/                   example event graphs for the command-line tool, expected results
  validation/                 axiom check, randomized checks, reference comparison
    native/                   the command-line tool egwalker-validate (ValidationDriver.lean)
    third_party/              authors' TypeScript reference (see THIRD_PARTY_NOTICES.md)
    data/                     the authors' editing traces (C2, S1; A1/A2 downloaded on demand)
    generated/                normalized trace prefixes and recorded results
  README.md                   this file
  PROOF_ARCHITECTURE.md       the proof development as a mathematical narrative
  PROOF_AUDIT.md              current proof status, assumptions, history
  IMPLEMENTATION_STATUS.md    status of each executable
  DESIGN_DECISIONS.md         modeling decisions and their rationale
  REFACTOR_OPPORTUNITIES.md   possible post-submission cleanups
  ARCHITECTURE_ASSESSMENT.md  assessment and outcome of the proof redesign
  THIRD_PARTY_NOTICES.md      provenance and licenses of bundled material
```

## Third-party material and licenses

The proofs and the executable use no third-party code. For validation only,
the repository bundles the authors' TypeScript reference implementation
(BSD-2-Clause, by Joseph Gentle; see
[`validation/third_party/eg-walker-reference/LICENSE`](validation/third_party/eg-walker-reference/LICENSE))
and editing traces from the Eg-walker paper's artifact. The *clownschool*
(C2) and *automerge-paper* (S1) traces are licensed CC BY 4.0; attribution is
in [`validation/data/ATTRIBUTION.md`](validation/data/ATTRIBUTION.md). Upstream
states no license for the *node_nodecc* (A1) and *git-makefile* (A2) traces,
nor for the reference implementation's test fixtures `am.json`,
`conformance.json`, `node_nodecc-raw.json` and `git-makefile-raw.json`. These
files and the A2-derived trace prefixes are therefore **not redistributed in
the submission archive**; A1/A2 can be downloaded as shown above, and the
reference fixtures are not used by this project (only by the reference's own
test suite).
Sources, licenses, modifications and open questions for every item are in
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

## References

1. Joseph Gentle and Martin Kleppmann. *Collaborative Text Editing with
   Eg-walker: Better, Faster, Smaller.* EuroSys 2025.
   [arXiv:2409.14252](https://arxiv.org/abs/2409.14252). Reference
   implementation: <https://github.com/josephg/eg-walker-reference>.
2. Hagit Attiya, Sebastian Burckhardt, Alexey Gotsman, Adam Morrison, Hongseok
   Yang and Marek Zawirski. *Specification and Complexity of Collaborative Text
   Editing.* PODC 2016. (The strong list specification.)
3. Matthew Weidner and Martin Kleppmann. *The Art of the Fugue: Minimizing
   Interleaving in Collaborative Text Editing.* IEEE Transactions on Parallel
   and Distributed Systems, 2025. [arXiv:2305.00583](https://arxiv.org/abs/2305.00583).
   (Fugue, the tree view of the list order, and forward/backward
   non-interleaving.)
4. Martin Kleppmann, Victor B. F. Gomes, Dominic P. Mulligan and Alastair R.
   Beresford. *Interleaving Anomalies in Collaborative Text Editors.* PaPoC
   2019. (Why non-interleaving matters.)
