import EgWalker.FastReplay
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Hash-indexed live-session step (playground adapter)

`extendEntry` (`LiveSession.lean`) applies the verified step
`replayOneEventWith (pvFromTable table e)`. Its list operations cost O(n²) per
event on an n-event history:
* `pvFromTable`/`unionIds` test `List.contains` and append `acc ++ [x]` for
  every member of the causal past;
* `prepareWith` checks `target.all (applied.any …)`;
* `eventsToRetreat`/`eventsToAdvance` test `List.contains` on both versions
  for every applied event;
* `table.lookup` scans the table.

`extendFast` computes **the same values** with hash sets and a hash map: the
same target list (in the same order), the same retreat/advance event lists,
the same Boolean checks, and then calls the unmodified `retreatAppliedEvent`,
`advanceAppliedEvent` and `applyNewEvent`. `LiveFastProof.lean` proves that
`extendFast` and `extendEntry` succeed and fail together, with the same error
message, and that on success the `ReplayContext` is identical
(`extendFast_sim`); so every theorem about `extendEntry` (in particular
`fastFold_topo_tagged`) applies to the fast session.

Not verified: the JSON adapter around it, and the Lean runtime's `HashMap`/
`HashSet` implementation beyond the `Std` lemmas the proof uses.
-/

namespace EgWalker

/-- A duplicate-free accumulator, kept **reversed**, with a hash set of its members. -/
abbrev IdAcc := List EventId × Std.HashSet EventId

/-- Add `x` unless present (the step of `unionIds`). -/
def addId (st : IdAcc) (x : EventId) : IdAcc :=
  if st.2.contains x then st else (x :: st.1, st.2.insert x)

/-- `pvFromTable`, computed with a hash map and a hash set: same members, same order
(after `reverse`). -/
def pvFast (m : Std.HashMap EventId (List EventId)) (e : Event) : IdAcc :=
  e.parents.foldl (fun st p => (m[p]?.getD []).foldl addId (addId st p)) ([], ∅)

/-- `changePrepareVersion` with the two versions given by hash-set membership. -/
def changePrepareFast (s : MergeState) (applied : EventGraph)
    (old new : Std.HashSet EventId) : Option MergeState := do
  let retreated <- (applied.filter (fun ev => old.contains ev.id && !(new.contains ev.id))).reverse.foldlM
    (fun current event => retreatAppliedEvent current event) s
  (applied.filter (fun ev => new.contains ev.id && !(old.contains ev.id))).foldlM
    (fun current event => advanceAppliedEvent current event) retreated

/-- A session entry: the verified `ReplayContext`, plus hash indexes of the
closure table, the applied event IDs and the current prepare version. -/
structure FastEntry where
  map : Std.HashMap EventId (List EventId)
  ctx : ReplayContext
  applied : Std.HashSet EventId
  version : Std.HashSet EventId

def emptyFastEntry : FastEntry := { map := ∅, ctx := emptyReplayContext, applied := ∅, version := ∅ }

/-- The session step of `extendEntry`, with hash-indexed lookups. -/
def extendFast (fe : FastEntry) (e : Event) : Except String FastEntry :=
  if (fe.map[e.id]?).isSome then
    throw s!"duplicate event {e.id.replica}:{e.id.seq}"
  else if !(e.parents.all (fun p => (fe.map[p]?).isSome)) then
    throw s!"event {e.id.replica}:{e.id.seq} has a missing causal parent"
  else
    let acc := pvFast fe.map e
    let target := acc.1.reverse
    let prepared :=
      if target.all (fun id => fe.applied.contains id) then
        changePrepareFast fe.ctx.merge fe.ctx.applied fe.version acc.2
      else none
    match prepared.bind (fun p => applyNewEvent p e) with
    | none => throw s!"Lean replay rejected event {e.id.replica}:{e.id.seq} (index out of range)"
    | some merged =>
      .ok { map := fe.map.insert e.id target,
            ctx := { merge := merged, applied := fe.ctx.applied ++ [e],
                     prepareVersion := e.id :: target },
            applied := fe.applied.insert e.id,
            version := acc.2.insert e.id }

end EgWalker
