import EgWalker.FastReplay
import Lean.Data.Json

/-!
# Playground merge engine (thin, unverified I/O adapter)

A long-running process that lets the playground's Python server use the
verified Eg-walker executable. It reads one JSON request per line on stdin and
writes one JSON response per line on stdout.

Request:
```
{"id": 7, "engine": "fast", "trace": true,
 "events": [{"r": 1, "s": 1, "p": [],       "ins": 0, "ch": "h"},
            {"r": 1, "s": 2, "p": [[1, 1]], "del": 0}]}
```
* `r`, `s`: the event ID (`EventId.replica`, `EventId.seq`);
* `p`: parent event IDs;
* `ins n` with `ch c`: insert the character `c` at index `n` of the author's
  document; `del n`: delete the character at index `n`.

Successful response:
```
{"id": 7, "ok": true, "engine": "fast", "events": 2, "text": "",
 "records": [{"id": [1, 1], "ch": "h", "visible": false, "left": null}],
 "deletions": [[[1, 2], [1, 1]]],
 "trace": [{"id": [1, 1], "retreat": [], "advance": [], "prepare": 0,
            "target": [1, 1], "effect": "h"}, ...]}
```
On rejection: `{"id": 7, "ok": false, "error": "..."}`.

**What is verified.** `text`, `records` and `deletions` come from the final
merge state of one of the existing executables, used unmodified:

* `fast`  (default): `replayFastState`, proved equal to `replayEgWalkerState`
  on structurally valid graphs (`fast_replay_eq`);
* `basic`: `replayEgWalkerState`, proved to satisfy the strong list
  specification (`egWalker_satisfies_strong_list_spec`).

`text` is `effectText` of that state, the document whose correctness
`merged_document_correct` states.

**What is not verified.** This file: JSON parsing and printing, and the
optional per-step `trace` for the visualization. The trace is produced by
running `fastFold`'s steps one at a time: the same `topologicalEvents`,
`closureTable` and `replayOneEventWith` calls in the same order, plus
`eventsToRetreat`/`eventsToAdvance` to report what each step retreats and
advances. As a safeguard, the response is an error if the trace's last
document differs from `text`.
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

private def idsJson (evs : EventGraph) : Json :=
  Json.arr (evs.map (fun e => idJson e.id)).toArray

private def runEngine (engine : String) (evs : EventGraph) :
    Except String (Option MergeState) :=
  match engine with
  | "fast" => .ok (replayFastState evs)
  | "basic" => .ok (replayEgWalkerState evs)
  | other => .error s!"unknown engine {other}"

/-- `fastFold`, one step at a time, recording each step for the visualization. -/
private def traceSteps (G : EventGraph) : Option (Array Json) := do
  let sch ← topologicalEvents G
  let table := closureTable sch
  let (_, steps) ← sch.foldlM (fun (acc : ReplayContext × Array Json) e => do
      let (ctx, steps) := acc
      let target := (table.lookup e.id).getD []
      let retreat := eventsToRetreat ctx.applied ctx.prepareVersion target
      let advance := eventsToAdvance ctx.applied ctx.prepareVersion target
      let ctx' ← replayOneEventWith target ctx e
      let hit : EventId := match e.op with
        | .insert _ _ => e.id
        | .delete _ => (recordedDeletionTarget ctx'.merge e.id).getD e.id
      let step := Json.mkObj [
        ("id", idJson e.id), ("retreat", idsJson retreat), ("advance", idsJson advance),
        ("prepare", Json.num target.length), ("target", idJson hit),
        ("effect", Json.str (String.ofList (effectText ctx'.merge.items)))]
      pure (ctx', steps.push step))
    (emptyReplayContext, #[])
  return steps

private def recordJson (item : MergeItem) : Json :=
  Json.mkObj [("id", idJson item.id), ("ch", Json.str (String.singleton item.value)),
    ("visible", Json.bool (visibleInEffect item)),
    ("left", match item.originLeft with | some l => idJson l | none => Json.null)]

private def handle (line : String) : Json :=
  match Json.parse line with
  | .error e => Json.mkObj [("ok", false), ("error", s!"bad JSON: {e}")]
  | .ok req =>
    let rid := (req.getObjVal? "id").toOption.getD Json.null
    let fail (msg : String) := Json.mkObj [("id", rid), ("ok", false), ("error", msg)]
    let engine := (req.getObjValAs? String "engine").toOption.getD "fast"
    let wantTrace := (req.getObjValAs? Bool "trace").toOption.getD false
    match (do
        let arr ← req.getObjValAs? (Array Json) "events"
        arr.toList.mapM parseEvent) with
    | .error e => fail e
    | .ok evs =>
      match runEngine engine evs with
      | .error e => fail e
      | .ok none => fail "Lean replay rejected the event graph (missing parent, cycle, duplicate ID or index out of range)"
      | .ok (some st) =>
        let text := String.ofList (effectText st.items)
        let base := [("id", rid), ("ok", Json.bool true), ("engine", Json.str engine),
          ("events", Json.num evs.length), ("text", Json.str text),
          ("records", Json.arr (st.items.map recordJson).toArray),
          ("deletions", Json.arr (st.deletions.map (fun d =>
              Json.arr #[idJson d.deletionId, idJson d.targetId])).toArray)]
        if !wantTrace then Json.mkObj base
        else match traceSteps evs with
          | none => fail "trace replay rejected the event graph"
          | some steps =>
            let last := if h : 0 < steps.size then
                (steps[steps.size - 1].getObjValAs? String "effect").toOption.getD "" else ""
            if last != text then fail "internal error: trace disagrees with the final document"
            else Json.mkObj (base ++ [("trace", Json.arr steps)])

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return   -- end of input
  let trimmed := line.trimAscii.toString
  unless trimmed.isEmpty do
    stdout.putStrLn (handle trimmed).compress
    stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
