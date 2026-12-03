# Eg-walker in Lean 4

A machine-checked formalization of Eg-walker, a collaborative text-editing
algorithm introduced by Joseph Gentle and Martin Kleppmann (EuroSys 2025).

This project implements the merge algorithm in Lean 4 and proves that it
satisfies the strong list specification for collaborative text editing.

Developed for CSCI 5535 (Foundations of Programming Languages) at the
University of Colorado Boulder.

**[Try the live demo at belle.rocks/eg-walker](https://belle.rocks/eg-walker)**

## Contributions

- Formalization of event graphs, causal dependencies, editing operations,
  and document versions.
- Executable implementation of the Eg-walker merge algorithm.
- Machine-checked proof of the strong list specification.
- Proofs of convergence and non-interleaving for concurrent typed passages.
- Verification of replay optimizations and their equivalence to basic replay.
- Validation against the authors' reference implementation and real-world
  editing traces.
- Interactive playground for exploring collaborative editing and event graphs.

## Main theorem

```lean
theorem egWalker_strong_list_spec :
    StrongListSpec egWalkerReplayTotal
```

The theorem establishes that the executable merge algorithm satisfies the
formalized strong list specification for valid event graphs.

## Repository structure

| Directory | Description |
| --- | --- |
| [EgWalker/](EgWalker/) | Lean formalization, executable implementation, correctness proofs, regression tests, and reference validation. |
| [egwalker-playground/](egwalker-playground/) | Interactive web playground powered by the Lean merge implementation. |

See [EgWalker/README.md](EgWalker/README.md) for detailed documentation
of the formalization, theorem statements, and validation procedures.

## Getting started

Install Lean using [elan](https://github.com/leanprover/elan).
The required toolchain is specified in `EgWalker/lean-toolchain`.

```sh
cd EgWalker

lake build
lake exe egwalker
lake env lean validation/AxiomCheck.lean
```

To run the command-line merge tool:

```sh
lake build egwalker-validate
.lake/build/bin/egwalker-validate basic examples/05_divergent_merge.json out.txt
cat out.txt
```

The Lean project has no external package dependencies.

## Interactive playground

**[Try the live demo at belle.rocks/eg-walker](https://belle.rocks/eg-walker)**

### Run locally

```sh
cd egwalker-playground
(cd lean-engine && lake build)
python3 server.py
```

Open http://localhost:8000 in your browser.

The playground uses the Lean merge implementation. The web interface,
server, event translation, and replica synchronization are outside the
scope of the formal verification.

## Scope

The project verifies an executable Lean model of Eg-walker rather than
the authors' production implementation. It prioritizes semantic
correctness and proof development over production-level performance.

## References and attribution

Research references are available in
[EgWalker/README.md](EgWalker/README.md).

Third-party code and datasets used for validation are documented in
[THIRD_PARTY_NOTICES.md](EgWalker/THIRD_PARTY_NOTICES.md).

## AI assistance

ChatGPT (OpenAI) and Claude (Anthropic) assisted with implementation,
proof development, debugging, and documentation. Formal proofs are
checked by Lean's kernel.
