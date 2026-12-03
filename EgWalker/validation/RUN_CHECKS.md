> **Historical note:** planning notes from Checkpoint 2; superseded by `validation/VALIDATION_README.md`.

# Executable verification plan

The available container does not have Lean or Lake and cannot download Lean from GitHub (DNS resolution failed). Therefore the newly written regression runner is **not yet compiled or executed**.

Once Lean 4.35.0 and Lake are available, from the project root run:

```sh
lake build
lake exe egwalker
```

`Main.lean` raises an IO error on the first failed test and should therefore terminate with a nonzero exit status. It covers sequential edits, concurrent insert/delete, concurrent deletion of the same insertion, permutation-invariance, and rejection of invalid indices, missing parents, duplicate IDs and causal cycles. The expected concurrent insertion order itself is **not** fixed by the permutation test; it must be compared with the author's reference implementation.

The following offline structural check was run successfully:

```sh
python3 validation/check_project.py
```

This confirms local import paths and test wiring only, not that Lean accepts any source file.

Next, convert representative author-reference editing histories to Lean `EventGraph` inputs, run both systems on the same histories and compare tagged/text outputs. Only then begin the full Clown School C2 comparison, ensuring that source transactions are expanded with the correct causal parent references.
