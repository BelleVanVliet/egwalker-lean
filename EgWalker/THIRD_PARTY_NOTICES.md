# Third-party material

**Submission archive.** Items whose license is not stated upstream (§5) are
**not included** in the submission archive: `validation/data/A1.json`,
`validation/data/A2.json`, the A2-derived prefixes in `validation/generated/`,
and the reference implementation's `testdata/am.json`, `conformance.json`,
`node_nodecc-raw.json` and `git-makefile-raw.json`. The optional visualization
outside the Lake project (with its derived files) is not included either.
`README.md` (*Building, running and checking*) shows how to download A1 and A2
with their SHA-256 values. The rows and sections below describe the
development repository.

This repository bundles third-party source code and editing traces. All of it
is used **only for validation**: testing the Lean executable against the
authors' reference implementation and against real editing histories. None of
it is imported by the Lean library, the proofs or the `egwalker` executable,
and `lake build` does not depend on it.

The project's own Lean code, scripts and documentation are not third-party
material and are not covered by this file.

Upstream facts below were checked on November 27, 2026, against the upstream
repositories named in each section. "Not stated upstream" means that no
license statement for that item was found there.

## Summary

| Local path | What it is | Upstream | License | Redistribution |
| --- | --- | --- | --- | --- |
| `validation/third_party/eg-walker-reference/` (code) | Eg-walker reference implementation (TypeScript) | [josephg/eg-walker-reference](https://github.com/josephg/eg-walker-reference), commit `7287f4b` | BSD-2-Clause (declared in upstream `package.json`) | permitted, with the license notice ([§1](#1-eg-walker-reference-implementation)) |
| `validation/third_party/eg-walker-reference/testdata/ff.json`, `ff-raw.json`, `ff.txt` | *friendsforever* editing trace | [josephg/editing-traces](https://github.com/josephg/editing-traces) | CC BY 4.0 | permitted, with attribution ([§3](#3-editing-traces-licensed-cc-by-40)) |
| `validation/third_party/eg-walker-reference/testdata/am.json`, `conformance.json` | test fixtures of the reference implementation | not stated upstream | not stated upstream | **unverified** ([§5](#5-items-whose-license-is-not-stated-upstream)) |
| `validation/third_party/eg-walker-reference/testdata/node_nodecc-raw.json`, `git-makefile-raw.json` | *node_nodecc* and *git-makefile* traces | reference implementation's test data | not stated upstream | **unverified** ([§5](#5-items-whose-license-is-not-stated-upstream)) |
| `validation/data/C2.json` | *clownschool* trace (dataset C2) | [josephg/egwalker-paper](https://github.com/josephg/egwalker-paper) `datasets/`, from [josephg/editing-traces](https://github.com/josephg/editing-traces) | CC BY 4.0 | permitted, with attribution ([§3](#3-editing-traces-licensed-cc-by-40)) |
| `validation/data/S1.json` | *automerge-paper* trace (dataset S1) | egwalker-paper `datasets/`, from [automerge/automerge-perf](https://github.com/automerge/automerge-perf) | CC BY 4.0 | permitted, with attribution ([§3](#3-editing-traces-licensed-cc-by-40)) |
| `validation/data/A1.json` | *node_nodecc* trace (dataset A1) | egwalker-paper `datasets/` | not stated upstream (content: Node.js `src/node.cc`, MIT) | **unverified** ([§5](#5-items-whose-license-is-not-stated-upstream)) |
| `validation/data/A2.json` | *git-makefile* trace (dataset A2) | egwalker-paper `datasets/` | not stated upstream (content: git's `Makefile`, GPL-2.0) | **unverified** ([§5](#5-items-whose-license-is-not-stated-upstream)) |
| `validation/generated/` and `../egwalker-playground/generated/`, `../egwalker-playground/static/c2_replay.json` | files derived by our scripts from C2, S1 and A2 | derived from the rows above | inherit the license of their source trace | see [§4](#4-files-derived-from-third-party-traces) |

`validation/fixtures/synthetic_trace.json` and the files derived from it
(`validation/generated/small_reference/`) are the project's own test data, not
third-party material.

## 1. Eg-walker reference implementation

| | |
| --- | --- |
| Location | `validation/third_party/eg-walker-reference/` |
| Upstream | <https://github.com/josephg/eg-walker-reference> |
| Pinned commit | `7287f4bc2c054984838b3582a27b4fea8f6d8161` (recorded in `validation/data/source_provenance.json`) |
| Author | Joseph Gentle (the `author` field of the upstream `package.json`) |
| License | `BSD-2-Clause` (the `license` field of the upstream `package.json`) |
| Modifications | None to the upstream files. `node_modules/` and `dist/` are not bundled; `validation/run_validation.sh` and `validation/native_validation.py` run `npm install` and `npx tsc` on first use. The file `LICENSE` in that directory was **added by this project** (see below). |

Upstream declares BSD-2-Clause only in `package.json`. The upstream
repository has no `LICENSE` file and states no copyright line or year (checked
at the upstream front page, README and pinned `package.json`). So that the
directory carries the license terms, this project added
`validation/third_party/eg-walker-reference/LICENSE` with the standard
BSD-2-Clause text. It names the package author but deliberately gives no
copyright year, because none is stated upstream.

The runtime dependencies installed by `npm install` (`binary-search`,
`priorityqueuejs`, and the development dependencies `typescript`,
`seed-random`, `@types/*`) are **not** bundled. They carry their own licenses,
which `npm` installs with each package.

## 2. Origin of the datasets

The four datasets in `validation/data/` are copies of the files with the same
names in the `datasets/` folder of
<https://github.com/josephg/egwalker-paper>, the artifact of the Eg-walker
paper (Gentle and Kleppmann, EuroSys 2025). That repository's README says the
datasets are derived from 7 raw traces in `datasets/raw/`, and refers to
<https://github.com/josephg/editing-traces> "for details & licensing
information". Its README licenses the paper text (CC BY 4.0) and the code in
`tools/` (ISC); it states no license for `datasets/`. This project includes
**no** code from `egwalker-paper/tools/`.

The datasets were identified by their content (each file stores its final
document in `endContent`):

| File | Raw trace | Identifying content |
| --- | --- | --- |
| `C2.json` | clownschool | the essay "Clowny Wowny" about clown school |
| `S1.json` | automerge-paper | the LaTeX source of the paper *A Conflict-Free Replicated JSON Datatype* |
| `A1.json` | node_nodecc | Node.js `src/node.cc` |
| `A2.json` | git-makefile | git's top-level `Makefile` |

Only `C2.json` has a recorded upstream URL and SHA-256
(`validation/data/source_provenance.json`); the local file still has that
SHA-256. The other three were copied from the same folder and are
not modified by this project, but no upstream hash is recorded for them.

## 3. Editing traces licensed CC BY 4.0

License: Creative Commons Attribution 4.0 International,
<https://creativecommons.org/licenses/by/4.0/>.

**clownschool** (`validation/data/C2.json`)
- Creator: Joseph Gentle. The license is stated in the editing-traces
  `concurrent_traces/README.md` ("This data set is provided under the CC BY
  4.0 license"). In editing-traces issue #5 (November 9, 2023) Joseph Gentle
  writes that he made all traces in that repository except the automerge-perf
  trace.
- Source: <https://github.com/josephg/editing-traces> (`concurrent_traces/`);
  the copy used here is `datasets/C2.json` of
  <https://github.com/josephg/egwalker-paper>, in the JSON format of that
  repository.
- Modifications: none to `C2.json`. Derived files: see §4.

**automerge-paper** (`validation/data/S1.json`)
- Creators: Martin Kleppmann (who prepared the trace) and the authors of the
  paper being written in it, Martin Kleppmann and Alastair R. Beresford, *A
  Conflict-Free Replicated JSON Datatype*, IEEE Transactions on Parallel and
  Distributed Systems 28(10):2733–2746, 2017.
- License statement: the automerge-perf README says "All material in this
  repository, including the editing trace, is made available under a Creative
  Commons Attribution 4.0 International License (CC-BY)", and that all authors
  of the paper consented to publishing the trace. It also notes that copyright
  in the *final published paper* was assigned to the IEEE and that the
  assignment is believed not to cover the editing trace. The license was added
  on September 24, 2024 (automerge-perf commits "Add CC-BY license" and "More
  detail on license"; see also editing-traces issue #5).
- Source: <https://github.com/automerge/automerge-perf>; the copy used here
  is `datasets/S1.json` of <https://github.com/josephg/egwalker-paper>,
  converted by that repository's tools into its JSON format.
- Modifications: none to `S1.json`. Derived files: see §4.

**friendsforever** (`validation/third_party/eg-walker-reference/testdata/ff.json`, `ff-raw.json`, `ff.txt`)
- Creator: Joseph Gentle (as for clownschool). License stated in the
  editing-traces `concurrent_traces/README.md` (CC BY 4.0).
- Source: <https://github.com/josephg/editing-traces>; bundled here as part of
  the reference implementation's test data (§1), unmodified.

Attribution notice for these traces, as it should appear when they are
redistributed:

> The *clownschool* and *friendsforever* editing traces are by Joseph Gentle,
> from <https://github.com/josephg/editing-traces>. The *automerge-paper*
> editing trace is by Martin Kleppmann and Alastair R. Beresford, from
> <https://github.com/automerge/automerge-perf>. All three are licensed under
> CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>). This repository
> uses the copies in <https://github.com/josephg/egwalker-paper> (`datasets/`)
> and in <https://github.com/josephg/eg-walker-reference> (`testdata/`). Files
> under `validation/generated/` and `egwalker-playground/` are modified
> (truncated and normalized) versions; see `THIRD_PARTY_NOTICES.md`, §4.

## 4. Files derived from third-party traces

Our scripts (`validation/prepare_trace.py`, `validation/run_validation.sh`,
`validation/run_other_traces.sh`, and the playground's `scripts/`) produce the
files below from the datasets. These are **modified** versions in the sense of
CC BY 4.0: they keep only a prefix of the trace (the first *N* events) and
rewrite it into a normalized event-graph format. Some are the documents
obtained by replaying such a prefix. Each `normalization_report.json` records
the source file and its SHA-256.

| Files | Source trace | Change |
| --- | --- | --- |
| `validation/generated/C2_200/`, `preview180/`, `playground180/`, `playground_C2_200/`, `normalization_report.json`, `reference.txt`, `lean.txt` | clownschool (C2), CC BY 4.0 | prefix, normalized; replayed documents |
| `validation/generated/S1_200/` | automerge-paper (S1), CC BY 4.0 | prefix, normalized |
| `validation/generated/playground_A2_500/`, `playground_A2_600/` | git-makefile (A2), license not stated upstream | prefix, normalized |
| `../egwalker-playground/generated/C2_*`, `../egwalker-playground/static/c2_replay.json` | clownschool (C2), CC BY 4.0 | prefix, normalized; replay frames |
| `../egwalker-playground/generated/A2_*` | git-makefile (A2), license not stated upstream | prefix, normalized; replayed document (`reference.txt`, git `Makefile` text) |

`validation/generated/native_results.json` records measurements for all four
datasets (event counts, document sizes, SHA-256 prefixes, timings). It
contains no trace content.

Producing a file with our own scripts does not remove the source's license:
derived files from CC BY 4.0 traces must keep the attribution above and state
that they were changed, which this section does. Files derived from A1/A2
carry the same uncertainty as their source (§5).

## 5. Items whose license is not stated upstream

No upstream statement licensing these files was found. Do not assume they are
CC BY 4.0.

| Files | What is known |
| --- | --- |
| `validation/data/A1.json`; `validation/third_party/eg-walker-reference/testdata/node_nodecc-raw.json` | The *node_nodecc* trace. Per the egwalker-paper `datasets/README.md`, it was generated with `dt git-import` from the Node.js git repository. Its document text is Node.js `src/node.cc`, which carries the MIT license notice "Copyright Joyent, Inc. and other Node contributors" (reproduced verbatim inside the trace). The trace also contains the names of 204 Node.js contributors from the public commit history (as agent IDs). editing-traces does not list this trace, and issue #5 does not mention it. |
| `validation/data/A2.json`; `validation/third_party/eg-walker-reference/testdata/git-makefile-raw.json`; derived A2 files in §4 | The *git-makefile* trace, generated with `dt git-import` from the git repository. Its document text is git's top-level `Makefile`. git is covered by the GNU GPL version 2 (git `README.md` and `COPYING`); the Makefile text itself has no license header. It contains the names of 375 git contributors as agent IDs. Not listed in editing-traces. |
| `validation/third_party/eg-walker-reference/testdata/am.json` | A trace of a LaTeX article written by a single agent named "jeremy". Its origin is not documented upstream. |
| `validation/third_party/eg-walker-reference/testdata/conformance.json` | Conformance test vectors of the reference implementation. No separate statement; probably covered by the reference implementation's BSD-2-Clause declaration, but this is not stated. |

The underlying source texts are open source (Node.js: MIT; git: GPL-2.0), and
both licenses permit redistribution with their notices. But the traces
themselves (the edit histories as compiled by the trace author) have no stated
license.

**Recommendation before making the repository public:** ask the trace author
(Joseph Gentle) to confirm the license of the `node_nodecc`, `git-makefile`
and `am.json` traces, for example in editing-traces issue #5. Until then, the
safest option for a public repository is to stop shipping these files and
download them on demand (as `validation/fetch_sources.py` already does for
C2): `validation/data/A1.json`, `validation/data/A2.json`, the A2-derived
files in `validation/generated/` and `../egwalker-playground/generated/`, and
the reference implementation's `testdata/` (which this project does not use;
only the reference's own tests use it). This affects only the A1/A2
validation runs, not the proofs or the C2/S1 validation.

## 6. Papers

The algorithm, the specification and the Fugue tree view come from the papers
cited in `README.md` (References). No text or code from those papers is
included, apart from short identifiers and definitions restated in Lean.
