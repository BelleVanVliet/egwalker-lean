# Dataset attribution (Published Trace Replay Explorer)

The playground publishes two precomputed replay files. Each is a **modified**
version of a published editing trace, as CC BY 4.0 uses the term: it keeps
only a prefix of the trace (the first *N* events), rewrites it into
single-character events in a normalized event-graph format, and adds the
per-event documents produced by the Lean executable `replayEgWalkerTrace`.

| File | Source trace | Creators | License | Change |
| --- | --- | --- | --- | --- |
| `static/c2_replay.json` | *clownschool* (dataset C2), <https://github.com/josephg/editing-traces> | Joseph Gentle | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) | first 200 events, normalized, replayed |
| `static/s1_replay.json` | *automerge-paper* (dataset S1), <https://github.com/automerge/automerge-perf> | Martin Kleppmann and Alastair R. Beresford (trace prepared by Martin Kleppmann) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) | first 2000 events, normalized, replayed |

Both copies were taken from the Eg-walker paper's artifact,
<https://github.com/josephg/egwalker-paper> (`datasets/C2.json`,
`datasets/S1.json`). The S1 source file's SHA-256 is
`3f2e68eae6272a4b7c31a7cbb05d76097ed20fceeb8cf12c2a1968ef25941fa7`.
The same credit is shown on the page under the explorer.

Neither the trace creators nor the licensors endorse this project. The
full upstream license statements are quoted in
`../EgWalker/THIRD_PARTY_NOTICES.md`, §3.

**Not published:** datasets A1 (*node_nodecc*) and A2 (*git-makefile*). No
license statement for them was found upstream (`THIRD_PARTY_NOTICES.md`, §5).
The server does not serve their replay files, the page does not offer them,
and `.gitignore` keeps them out of the repository.
`setup_replays.sh A1|A2` still works for local, private use.
