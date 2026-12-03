# Third-party notices

This project includes third-party code and editing traces for validation.
These materials are not dependencies of the Lean formalization or its proofs.

## Eg-walker reference implementation

- Author: Joseph Gentle
- Source: https://github.com/josephg/eg-walker-reference
- Commit: `7287f4bc2c054984838b3582a27b4fea8f6d8161`
- License: BSD-2-Clause
- Location: `validation/third_party/eg-walker-reference/`

The upstream license is declared in `package.json`. The license terms
are provided in the bundled
[LICENSE](validation/third_party/eg-walker-reference/LICENSE) file.

The included upstream source files are unmodified.

## Editing traces

The following datasets are licensed under the
[Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/).

| Dataset | Creator(s) | Original source |
| --- | --- | --- |
| C2 (clownschool) | Joseph Gentle | [editing-traces](https://github.com/josephg/editing-traces) |
| S1 (automerge-paper) | Martin Kleppmann and Alastair R. Beresford | [automerge-perf](https://github.com/automerge/automerge-perf) |
| friendsforever | Joseph Gentle | [editing-traces](https://github.com/josephg/editing-traces) |

The C2 and S1 datasets in `validation/data/` are sourced from the
[Eg-walker paper artifact](https://github.com/josephg/egwalker-paper).

The friendsforever dataset is included in the reference implementation's
`testdata/` directory.

The original dataset copies are unmodified.

## Derived datasets

Generated validation fixtures, normalized event graphs, truncated
editing histories, replayed documents, and playground replay data derived
from the datasets above retain their source attribution and CC BY 4.0
license.

Modifications include truncation, normalization into the project's event
graph format, and replay of editing operations.

Independently generated synthetic fixtures and benchmark measurements
are produced by this project.
