import EgWalker
import Lean.Data.Json

/-!
# Native validation driver

Compiled as `lake build egwalker-validate`. It reads a normalized trace
(`egwalker-lean-v1` JSON from `validation/prepare_trace.py`) at run time,
replays it with the chosen executable, and writes the visible document.

Usage: `.lake/build/bin/egwalker-validate (basic|opt|optfast|optmemo|fast) normalized.json out.txt`

* `basic`   — `replayEgWalker` (verified basic engine)
* `opt`     — `replayOpt` (history clearing, `criticalAfter`; proved equal)
* `optfast` — `replayOptFast` (cheap detection; proved equal on valid graphs)
* `optmemo` — `replayOptMemo` (cheap detection, parent versions computed once;
  proved equal on valid graphs). Use this one for validation runs.
* `fast`    — `replayFast` (basic algorithm with a memoized causal-closure table;
  proved equal on valid graphs: `fast_replay_eq`)

This replaces compiling a generated list literal for every trace. The original
interpreted method (`C2ValidationMain.lean` with `lake env lean --run`) is still
produced by `prepare_trace.py`.
-/

open EgWalker Lean

def parseId (j : Json) : Except String EventId := do
  let r ← j.getObjValAs? Nat "replica"
  let s ← j.getObjValAs? Nat "seq"
  return { replica := r, seq := s }

def parseEvent (j : Json) : Except String Event := do
  let id ← parseId (← j.getObjVal? "id")
  let ps ← (← j.getObjValAs? (Array Json) "parents").toList.mapM parseId
  let ty ← j.getObjValAs? String "type"
  let pos ← j.getObjValAs? Nat "position"
  let op ← match ty with
    | "insert" => do
        let v ← j.getObjValAs? String "value"
        match v.toList with
        | [c] => pure (EditOp.insert pos c)
        | _ => throw s!"insert value must be one character: {v}"
    | "delete" => pure (EditOp.delete pos)
    | other => throw s!"unknown event type {other}"
  return { id, parents := ps, op }

def main (args : List String) : IO UInt32 := do
  let [mode, input, output] := args
    | IO.eprintln "usage: egwalker-validate (basic|opt|optfast|optmemo|fast) normalized.json out.txt"; return 2
  let text ← IO.FS.readFile input
  let json ← IO.ofExcept (Json.parse text)
  let evs ← IO.ofExcept (do
    let arr ← json.getObjValAs? (Array Json) "events"
    arr.toList.mapM parseEvent)
  let result := match mode with
    | "basic" => replayEgWalker evs
    | "opt" => replayOpt evs
    | "optfast" => replayOptFast evs
    | "optmemo" => replayOptMemo evs
    | "fast" => replayFast evs
    | _ => none
  match result with
  | none => IO.eprintln s!"replay ({mode}) rejected the trace or unknown mode"; return 1
  | some doc =>
      IO.FS.writeFile output (String.ofList doc)
      return 0
