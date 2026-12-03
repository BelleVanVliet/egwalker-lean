> **Historical note:** planning notes from Checkpoint 2; superseded by `validation/VALIDATION_README.md`.

# Checkpoint 2 validation: Clown School (C2)

## Sources

- Paper artifact (authoritative, frozen snapshot): https://zenodo.org/records/13823409
- Paper repository, trace: https://github.com/josephg/egwalker-paper/blob/master/datasets/C2.json
- Paper repository, reference: https://github.com/josephg/egwalker-paper/tree/master/eg-walker-reference
- Standalone TypeScript reference: https://github.com/josephg/eg-walker-reference

C2 is the authors' concurrent Clown School trace. The paper's benchmark version is duplicated 25 times; prefer a small prefix for debugging, then the full C2 trace for final validation. Dataset edits are transactions with patches; they are not directly the single-character `Event` records used by this Lean model.

## Comparison protocol

1. Pin and record the exact paper-artifact commit and dataset version. Prefer the Zenodo archived snapshot for final reproducibility.
2. Inspect C2.json's transaction and patch schema. Convert each transaction into single-character insert/delete events with explicit parent frontiers. Preserve causality and per-replica operation order. Record and justify any choices about transaction-to-event expansion and character indexing.
3. Run the same converted history through the authors' TypeScript reference and the Lean Eg-walker implementation. Do not assume a paper benchmark length or percentage is an expected final document string.
4. Compare full **visible documents** byte-for-byte (after specifying matching Unicode encoding/normalization) and report the first mismatch. Also compare several causal prefixes and two delivery orderings to test convergence.
5. Run simpler sequential, concurrent-insert, and concurrent-delete fixtures first to isolate errors. Record each fixture's provenance and expected output.
6. Record versions/commits, exact commands, total events, checksum of inputs, checksums of outputs, differences, and any excluded cases.

## Status (2026-11-12)

- [x] Identified official C2 dataset location and reference implementation.
- [x] Created output comparison utility (`compare_documents.py`).
- [ ] Downloaded and inspected C2 trace locally.
- [ ] Implemented and tested transaction-to-event conversion.
- [ ] Completed executable Lean merge (`egWalkerReplay`).
- [ ] Produced reference output from the same normalized events.
- [ ] Produced Lean output for those events.
- [ ] Compared small fixtures and C2 outputs; archived results.
- [ ] Validated the resulting correctness claims with machine-checked Lean proofs (separate from testing).

### Important distinction

Matching the authors' reference is strong **experimental conformance evidence** for Checkpoint 2; it is not a universal formal proof of the Strong List Specification. All unchecked steps must remain unchecked until executed.
