import EgWalker.Optimized
import EgWalker.ReplayEngine

/-!
# Tombstone compression and clearing: the executables

All executables that discard deleted records ("tombstones") at critical
versions (`criticalAfter`, `EgWalker/Optimized.lean`). Each of them reuses the
verified basic step `replayOneEvent` unchanged and only edits the context
between steps. Their correctness proofs are in `Proofs/Tombstone/` and
`Proofs/Clearing/`; this module contains no proofs.

| Executable | Discards | When | Proved |
| --- | --- | --- | --- |
| `replayCompressedAt G k` | tombstones whose predecessor is a tombstone (`tailTombIds`) | once, after `k` events | `compressed_replay_eq` |
| `replayCompressedOnline G` | the same | after every critical version | `online_replay_eq` |
| `replayClearedAt G k` | every tombstone (`clearTombstones`) | once, after `k` events | `cleared_document_eq'` |
| `replayFullClearing G` | every tombstone | once, at the last critical version | `fullClearing_document_eq` |
| `replayRepeatedClearing G` | every tombstone | after every critical version | `repeatedClearing_document_eq` |

Compression keeps the first tombstone of every run, so the result is exactly
the basic state minus the compressed records. Full clearing changes the
`rightParent` metadata of later records, so only the visible documents agree
(`tomb_states_differ`, `fullExample_states_differ`).
-/

namespace EgWalker

/-! ## Removing records by ID -/

/-- Remove the records whose IDs are in `R`. -/
def dropIds (R : List EventId) (items : MergeItems) : MergeItems :=
  items.filter (fun x => !R.contains x.id)

def dropState (R : List EventId) (s : MergeState) : MergeState :=
  { s with items := dropIds R s.items }

def dropCtx (R : List EventId) (c : ReplayContext) : ReplayContext :=
  { c with merge := dropState R c.merge }

/-! ## Tombstone-run compression -/

/-- IDs of tombstones whose predecessor is also a tombstone. -/
def tailTombIds (items : MergeItems) : List EventId :=
  (List.range items.length).filterMap (fun j =>
    match items[j]?, items[j - 1]? with
    | some x, some p => if j ≥ 1 && !x.effectVisible && !p.effectVisible then some x.id else none
    | _, _ => none)

/-- Tombstone-run compression of a record list. -/
def compressTombstones (items : MergeItems) : MergeItems := dropIds (tailTombIds items) items

/-- Tombstone-run compression replay: replay `k` scheduled events, compress the
    tombstone runs, then continue. Meaningful at a critical version. -/
def replayCompressedAt (G : EventGraph) (k : Nat) : Option MergeState := do
  let sch <- topologicalEvents G
  let c <- (sch.take k).foldlM (replayOneEvent G) emptyReplayContext
  let f <- (sch.drop k).foldlM (replayOneEvent G) (dropCtx (tailTombIds c.merge.items) c)
  return f.merge

def compressCtx (c : ReplayContext) : ReplayContext := dropCtx (tailTombIds c.merge.items) c

/-- Replay `post` (scheduled from index `k`), compressing after critical versions. -/
def onlineFold (G sch : EventGraph) : Nat → EventGraph → ReplayContext → Option ReplayContext
  | _, [], c => some c
  | k, e :: rest, c =>
      match replayOneEvent G c e with
      | none => none
      | some c' =>
          onlineFold G sch (k + 1) rest
            (if criticalAfter G (sch.take k) e (sch.drop (k + 1)) then compressCtx c' else c')

def replayCompressedOnline (G : EventGraph) : Option MergeState := do
  let sch <- topologicalEvents G
  let c <- onlineFold G sch 0 sch emptyReplayContext
  return c.merge

/-! ## Full tombstone clearing -/

/-- Full tombstone clearing: drop deleted records and their deletion log
    entries. Intended for use at a critical version after the prepare state has
    reached it; there it preserves the visible document (`cleared_document_eq'`,
    `repeatedClearing_document_eq`), although not the exact record list. -/
def clearTombstones (s : MergeState) : MergeState :=
  let kept := s.items.filter (·.effectVisible)
  { items := kept, deletions := s.deletions.filter (fun d => kept.any (·.id == d.targetId)) }

/-- Drop every tombstone of the merge state. -/
def clearCtx (c : ReplayContext) : ReplayContext := { c with merge := clearTombstones c.merge }

/-- Tombstone-clearing replay: replay the first `k` scheduled events with the
    basic engine, clear tombstones, then continue. At a critical version
    (`criticalAfter`) it computes the basic replay's document
    (`cleared_document_eq'`, `Proofs/Clearing/FullClearing.lean`). -/
def replayClearedAt (G : EventGraph) (k : Nat) : Option MergeState := do
  let sch <- topologicalEvents G
  let c <- (sch.take k).foldlM (replayOneEvent G) emptyReplayContext
  let c' : ReplayContext := { c with merge := clearTombstones c.merge }
  let f <- (sch.drop k).foldlM (replayOneEvent G) c'
  return f.merge

/-- Is the version after `k + 1` scheduled events critical? -/
def criticalAt (G sch : EventGraph) (k : Nat) : Bool :=
  match sch[k]? with
  | some e => criticalAfter G (sch.take k) e (sch.drop (k + 1))
  | none => false

/-- The last critical position (number of events before clearing), or `0`. -/
def lastCriticalPoint (G sch : EventGraph) : Nat :=
  match (List.range sch.length).reverse.find? (criticalAt G sch) with
  | some k => k + 1
  | none => 0

/-- **Full-clearing replay**: clear every tombstone at the last critical version. -/
def replayFullClearing (G : EventGraph) : Option MergeState := do
  let sch <- topologicalEvents G
  replayClearedAt G (lastCriticalPoint G sch)

/-- Replay `post` (scheduled from index `k`), clearing every tombstone after
    each critical version. -/
def repeatedClearFold (G sch : EventGraph) : Nat → EventGraph → ReplayContext → Option ReplayContext
  | _, [], c => some c
  | k, e :: rest, c =>
      match replayOneEvent G c e with
      | none => none
      | some c' =>
          repeatedClearFold G sch (k + 1) rest
            (if criticalAfter G (sch.take k) e (sch.drop (k + 1)) then clearCtx c' else c')

/-- **Repeated full-clearing replay**: clear every tombstone at every critical version. -/
def replayRepeatedClearing (G : EventGraph) : Option MergeState := do
  let sch <- topologicalEvents G
  let c <- repeatedClearFold G sch 0 sch emptyReplayContext
  return c.merge

/-- Number of clearings the repeated full-clearing replay performs (diagnostics). -/
def repeatedClearCount (G : EventGraph) : Nat :=
  match topologicalEvents G with
  | none => 0
  | some sch => ((List.range sch.length).filter (criticalAt G sch)).length

end EgWalker
