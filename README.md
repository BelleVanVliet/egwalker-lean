# Eg-walker in Lean 4

A machine-checked formalization of **Eg-walker**, the collaborative
text-editing algorithm of Gentle and Kleppmann (EuroSys 2025), in Lean 4.
It includes an executable implementation of the merge algorithm and a proof
that it satisfies the strong list specification of Attiya et al. Course
project for CSCI 5535 (Foundations of Programming Languages), University of
Colorado Boulder.

| Directory | What it is |
| --- | --- |
| [`EgWalker/`](EgWalker/) | **The formalization**: a self-contained Lean 4 / Lake project with definitions, executable algorithm, proofs, the command-line tool `egwalker-validate`, regression tests and reference validation. Start with [`EgWalker/README.md`](EgWalker/README.md). |
| [`egwalker-playground/`](egwalker-playground/) | An optional web page for exploring event graphs and replay, not needed for the formalization. Every document it shows is computed by the **formally verified Lean merge** (`replayFastState`), called live through a small Lean adapter; the web page, the translation of edits into events, the server and the replica synchronization are **not** formally verified. Deployable on Render (`render.yaml`). See [`egwalker-playground/README.md`](egwalker-playground/README.md). |

## Quick start

```sh
cd EgWalker
lake build                                  # library, all proofs, regression runner
lake exe egwalker                           # regression suite
lake env lean validation/AxiomCheck.lean    # axioms of the main theorems
lake build egwalker-validate                # command-line merge tool
.lake/build/bin/egwalker-validate basic examples/05_divergent_merge.json out.txt && cat out.txt
```

Lean 4.35.0 is installed automatically by [elan](https://github.com/leanprover/elan)
from `EgWalker/lean-toolchain`. The Lean project has no external dependencies
and does not use the playground.

Playground:

```sh
cd egwalker-playground
(cd lean-engine && lake build)
python3 server.py            # http://localhost:8000
```

Third-party material and its licenses: [`EgWalker/THIRD_PARTY_NOTICES.md`](EgWalker/THIRD_PARTY_NOTICES.md).
