import EgWalker.FastReplay
import LiveFast
import Lean.Data.Json
import Std.Data.HashMap

/-!
# Incremental live-document session (playground adapter)

A long-running process for the live document. It keeps, per document version,
the verified memoized replay's state (`closureTable` and `ReplayContext`) in
memory, so a new edit replays only its own events instead of the whole
history. JSON in, JSON out, one request per line:

```
{"id":1,"op":"extend","from":null,"to":0,"events":[{"r":0,"s":0,"p":[],"ins":0,"ch":"C"}]}
{"id":2,"op":"extend","from":0,"to":1,"events":[...],"tagged":true}
{"id":3,"op":"drop","keys":[0]}
{"id":4,"op":"full","events":[...]}          -- reference: replayFastState
```

**Which code computes the document.** Each event is applied by
`replayOneEventWith` (the step of `fastFold`/`replayFastState`) with the
parent version from `pvFromTable` (the entry `closureTable` would hold), in
the order the server appended events (`from`'s order, then `events`). The
adapter checks that this order is a topological order of the version's event
set: every ID is fresh and every parent was applied earlier. So the state of
version `V` is `fastFold (closureTable L) L emptyReplayContext` for that order
`L` (a topological order of `V`), not along `topologicalEvents V`.

**Why that is the verified document.** `LiveSessionProof.lean` proves, with
only the standard axioms:
* `extendEntry_valid`: after appending events in order `L`, an entry is
  `closureTable L` and `fastFold (closureTable L) L emptyReplayContext`;
* `fastFold_topo_tagged`: for a structurally valid `G` and any topological
  order `L` covering `G`, if the replay of `G` succeeds, that fold gives
  exactly `replayEgWalkerTagged G` (identities and characters).
The proofs reuse `closureTable_verEq`, `fast_step`, `lockstep` and
`partial_replay` (which rests on `order_independence`). Not machine-checked:
that the adapter's runtime checks (fresh IDs, parents applied earlier) imply
`StructurallyValid` and `TopoOrder` for the version's event set.

**Hash-indexed step.** The process stores `FastEntry`s and runs `extendFast`
(`LiveFast.lean`), which computes the same target, retreat/advance lists and
checks as `extendEntry` with hash sets instead of list scans.
`LiveFastProof.lean` proves `extendFast_sim` (same errors; on success the
identical `ReplayContext`) and `fastSession_tagged` (the fold of `extendFast`
gives `replayEgWalkerTagged G`). `extendEntry` stays as the reference step.

**Not verified.** JSON, the version cache, and this file's bookkeeping.
-/

open EgWalker Lean

private def parseId (j : Json) : Except String EventId := do
  let arr ← j.getArr?
  match arr.toList with
  | [r, s] => return { replica := ← r.getNat?, seq := ← s.getNat? }
  | _ => throw "an event ID must be [replica, seq]"

private def parseEvent (j : Json) : Except String Event := do
  let r ← j.getObjValAs? Nat "r"
  let s ← j.getObjValAs? Nat "s"
  let ps ← (← j.getObjValAs? (Array Json) "p").toList.mapM parseId
  let op ← match j.getObjValAs? Nat "ins", j.getObjValAs? Nat "del" with
    | .ok n, .error _ =>
      match (← j.getObjValAs? String "ch").toList with
      | [c] => pure (EditOp.insert n c)
      | _ => throw "\"ch\" must be exactly one character"
    | .error _, .ok n => pure (EditOp.delete n)
    | _, _ => throw "an event needs exactly one of \"ins\" or \"del\""
  return { id := { replica := r, seq := s }, parents := ps, op }

private def idJson (id : EventId) : Json :=
  Json.arr #[Json.num id.replica, Json.num id.seq]

/-- The memoized replay state of one version. -/
structure Entry where
  table : List (EventId × List EventId)
  ctx : ReplayContext

def emptyEntry : Entry := { table := [], ctx := emptyReplayContext }

/-- Append one event: the step of `fastFold`, with `closureTable`'s next entry. -/
def extendEntry (en : Entry) (e : Event) : Except String Entry :=
  if (en.table.lookup e.id).isSome then
    throw s!"duplicate event {e.id.replica}:{e.id.seq}"
  else if !(e.parents.all (fun p => (en.table.lookup p).isSome)) then
    throw s!"event {e.id.replica}:{e.id.seq} has a missing causal parent"
  else
    let target := pvFromTable en.table e
    match replayOneEventWith target en.ctx e with
    | none => throw s!"Lean replay rejected event {e.id.replica}:{e.id.seq} (index out of range)"
    | some ctx => .ok { table := en.table ++ [(e.id, target)], ctx }

private def taggedJson (doc : List (EventId × Char)) : Json :=
  Json.arr (doc.map (fun (id, c) => Json.arr #[idJson id, Json.str (String.singleton c)])).toArray

private def answer (rid : Json) (items : MergeItems) (n : Nat) (tagged : Bool) : Json :=
  let base := [("id", rid), ("ok", Json.bool true), ("events", Json.num n),
    ("text", Json.str (String.ofList (effectText items)))]
  Json.mkObj (if tagged then base ++ [("tagged", taggedJson (effectTaggedDocument items))] else base)

def handle (store : IO.Ref (Std.HashMap Nat FastEntry)) (line : String) : IO Json := do
  match Json.parse line with
  | .error e => return Json.mkObj [("ok", false), ("error", s!"bad JSON: {e}")]
  | .ok req =>
    let rid := (req.getObjVal? "id").toOption.getD Json.null
    let fail (msg : String) := Json.mkObj [("id", rid), ("ok", false), ("error", msg)]
    let tagged := (req.getObjValAs? Bool "tagged").toOption.getD false
    let events : Except String (List Event) := do
      (← req.getObjValAs? (Array Json) "events").toList.mapM parseEvent
    match (req.getObjValAs? String "op").toOption.getD "" with
    | "drop" =>
      let keys := ((req.getObjValAs? (Array Nat) "keys").toOption.getD #[])
      store.modify (fun m => keys.foldl (fun m k => m.erase k) m)
      return Json.mkObj [("id", rid), ("ok", true)]
    | "full" =>
      match events with
      | .error e => return fail e
      | .ok evs =>
        match replayFastState evs with
        | none => return fail "Lean replay rejected the event graph"
        | some st => return answer rid st.items evs.length tagged
    | "extend" =>
      let m ← store.get
      let start : Except String FastEntry :=
        match (req.getObjValAs? Nat "from").toOption with
        | none => .ok emptyFastEntry
        | some k => match m.get? k with
          | some en => .ok en
          | none => .error s!"unknown version {k}"
      match (req.getObjValAs? Nat "to").toOption, start, events with
      | none, _, _ => return fail "missing \"to\""
      | _, .error e, _ | _, _, .error e => return fail e
      | some to, .ok en, .ok evs =>
        match evs.foldlM extendFast en with
        | .error e => return fail e
        | .ok en' =>
          store.modify (·.insert to en')
          return answer rid en'.ctx.merge.items en'.ctx.applied.length tagged
    | other => return fail s!"unknown op {other}"

partial def loop (store : IO.Ref (Std.HashMap Nat FastEntry)) (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let trimmed := line.trimAscii.toString
  unless trimmed.isEmpty do
    stdout.putStrLn (← handle store trimmed).compress
    stdout.flush
  loop store stdin stdout

def main : IO Unit := do
  let store ← IO.mkRef ({} : Std.HashMap Nat FastEntry)
  loop store (← IO.getStdin) (← IO.getStdout)
