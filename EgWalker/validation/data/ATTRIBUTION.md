# Attribution for the editing traces in this directory

Details, sources and the evidence for each statement: `../../THIRD_PARTY_NOTICES.md`.

| File | Trace | Creator | License |
| --- | --- | --- | --- |
| `C2.json` | clownschool | Joseph Gentle, <https://github.com/josephg/editing-traces> | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| `S1.json` | automerge-paper | Martin Kleppmann and Alastair R. Beresford, <https://github.com/automerge/automerge-perf> | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| `A1.json` | node_nodecc (generated from the Node.js git history; text: Node.js `src/node.cc`, MIT) | not stated upstream | **not stated upstream** |
| `A2.json` | git-makefile (generated from the git history; text: git's `Makefile`, GPL-2.0) | not stated upstream | **not stated upstream** |

All four files are unmodified copies of `datasets/` in
<https://github.com/josephg/egwalker-paper> (Gentle and Kleppmann, EuroSys 2025),
stored in that repository's JSON format. Files derived from them by this
project's scripts (prefixes of the traces, normalized) are under
`../generated/`; they are modified versions and keep this attribution.

A1.json and A2.json are not included in the submission archive because no
license is stated upstream; `README.md` shows how to download them.

The S1 trace records the writing of the paper *A Conflict-Free Replicated JSON
Datatype* (IEEE TPDS 28(10), 2017). Copyright in the final published paper was
assigned to the IEEE; the automerge-perf authors state that this assignment
does not cover the editing trace, which they license under CC BY 4.0.

`source_provenance.json` records the upstream URL and SHA-256 of `C2.json`
and the pinned commit of the reference implementation.
