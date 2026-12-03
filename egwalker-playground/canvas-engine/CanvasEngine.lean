import EgWalker
import Lean.Data.Json

/- Unverified I/O adapter. All stroke ordering comes from the existing
   replayFastState implementation; payloads remain outside Lean. -/
open EgWalker Lean

private def parseId (j : Json) : Except String EventId := do
  let r ← j.getObjValAs? Nat "replica"
  let s ← j.getObjValAs? Nat "seq"
  return { replica := r, seq := s }

private def parseEvent (j : Json) : Except String Event := do
  let id ← parseId (← j.getObjVal? "id")
  let parents ← (← j.getObjValAs? (Array Json) "parents").toList.mapM parseId
  let ty ← j.getObjValAs? String "type"
  let pos ← j.getObjValAs? Nat "position"
  let op ← match ty with
    | "insert" => pure (EditOp.insert pos 'o')
    | "delete" => pure (EditOp.delete pos)
    | _ => throw "unknown event type"
  return { id, parents, op }

private def handle (line : String) : Except String Json := do
  let req ← Json.parse line
  let evs ← (← req.getObjValAs? (Array Json) "events").toList.mapM parseEvent
  match replayFastState evs with
  | none => throw "Lean rejected canvas event graph"
  | some st =>
    let ids := (effectTaggedDocument st.items).map (fun (id, _) =>
      Json.arr #[Json.num id.replica, Json.num id.seq])
    return Json.mkObj [("ok", true), ("order", Json.arr ids.toArray)]

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let reply := match handle line with
    | .ok j => j
    | .error e => Json.mkObj [("ok", false), ("error", e)]
  (← IO.getStdout).putStrLn reply.compress
