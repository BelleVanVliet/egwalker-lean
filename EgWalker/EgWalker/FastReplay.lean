import EgWalker.ReplayEngine

namespace EgWalker

/-!
# Replay with a memoized causal-closure table

The basic engine recomputes `parentVersionIds G e` (a fixed-round closure
over the whole graph) twice per event, which dominates its running time. This
executable computes all parent versions once, in schedule order:
`pv(e) = e.parents ∪ ⋃ { pv(p) | p ∈ e.parents }`. It then replays with those
lists.

The lists may differ from `parentVersionIds` as *lists*, but they have the same
members (`closureTable_mem`). The replay depends on versions only through
membership, so `replayFastState G = replayEgWalkerState G` on structurally
valid graphs (`fast_replay_eq`).
-/

/-- Insert the members of `xs` that are not yet present. -/
def unionIds (acc xs : List EventId) : List EventId :=
  xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc

/-- Parent version of `e`, given the versions of earlier events. -/
def pvFromTable (table : List (EventId × List EventId)) (e : Event) : List EventId :=
  e.parents.foldl (fun acc p => unionIds (unionIds acc [p]) ((table.lookup p).getD [])) []

/-- Parent versions of all scheduled events, in schedule order. -/
def closureTable (sch : EventGraph) : List (EventId × List EventId) :=
  sch.foldl (fun t e => t ++ [(e.id, pvFromTable t e)]) []

/-- Prepare with an explicitly supplied target version. -/
def prepareWith (s : MergeState) (applied : EventGraph) (current target : List EventId) :
    Option MergeState :=
  if target.all (fun id => applied.any (fun e => e.id == id)) then
    changePrepareVersion s applied current target
  else none

/-- One replay step with an explicitly supplied parent version. -/
def replayOneEventWith (target : List EventId) (ctx : ReplayContext) (next : Event) :
    Option ReplayContext := do
  let prepared <- prepareWith ctx.merge ctx.applied ctx.prepareVersion target
  let merged <- applyNewEvent prepared next
  return { merge := merged, applied := ctx.applied ++ [next], prepareVersion := next.id :: target }

def fastFold (table : List (EventId × List EventId)) : EventGraph → ReplayContext → Option ReplayContext
  | [], c => some c
  | e :: rest, c => do
      let c' <- replayOneEventWith ((table.lookup e.id).getD []) c e
      fastFold table rest c'

def replayFastState (G : EventGraph) : Option MergeState := do
  let sch <- topologicalEvents G
  let c <- fastFold (closureTable sch) sch emptyReplayContext
  return c.merge

def replayFast (G : EventGraph) : Option Document :=
  (replayFastState G).map (fun s => effectText s.items)

def replayFastTagged (G : EventGraph) : Option (List (EventId × Char)) :=
  (replayFastState G).map (fun s => effectTaggedDocument s.items)

end EgWalker
