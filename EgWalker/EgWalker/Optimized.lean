import EgWalker.CausalTransitions
import EgWalker.InsertionIntegration

namespace EgWalker

/-!
# Optimized Eg-walker replay: critical versions

An independent executable that leaves the verified basic engine
(`replayOneEvent`, `replayEgWalkerState`) untouched.

## Critical versions

Let `done ++ e :: rest` be the topological schedule. The version reached after
`e` is **critical** (`criticalAfter`) when:

1. every event already replayed (`done ++ [e]`) is in `e`'s own version
   `e.id :: parentVersionIds G e`, so the current prepare version covers the
   whole past; and
2. every later event in `rest` has all of `done ++ [e]` in its causal past.

Condition 2 is the paper's definition: every event is either before the version or
after all of it. Condition 1 makes the version the prepare version the replay is
actually in after `e`.

## History clearing at critical versions (`optStep`, `clearHistory`)

After a critical version, no later event can retreat or advance an event
before it: those events are in every later prepare version. The optimized
replay therefore *forgets* them. It keeps only:

* `recent`: the events since the last critical version, which are the only
  candidates for retreat and advance;
* `base`: the IDs before it, which are dropped from every version it stores.

Retreat/advance planning (`eventsToRetreat`, `eventsToAdvance`) then scans
only `recent`, not the whole history. The merge state (the record list) is
not changed. `optimized_replay_eq` proves that the resulting states are
*identical* to the basic replay's.

Tombstone compression and clearing (also discarding deleted records at a
critical version, as in the paper's placeholder optimization) are implemented
separately, in `EgWalker/Tombstones.lean` (`clearTombstones`,
`replayClearedAt`, `replayFullClearing`, `replayRepeatedClearing`, and the
run-compressing `replayCompressedAt`, `replayCompressedOnline`). The record lists differ from the basic replay's (later
records may get a different `rightParent`; `tomb_states_differ`), but the
visible document is **proved** to be preserved at a critical version, with
concurrent insertions and deletions unrestricted: once
(`cleared_document_eq'`, `Proofs/Clearing/FullClearing.lean`) and at every critical
version (`repeatedClearing_document_eq`, `Proofs/Clearing/RepeatedFullClearing.lean`).
-/

/-- Is the version after `e` critical, given the events before it and after it? -/
def criticalAfter (G : EventGraph) (done : EventGraph) (e : Event) (rest : EventGraph) : Bool :=
  let V := e.id :: parentVersionIds G e
  (done ++ [e]).all (fun x => V.contains x.id) &&
    rest.all (fun f => (done ++ [e]).all (fun x => (parentVersionIds G f).contains x.id))

/-- State of the optimized replay. -/
structure OptContext where
  merge : MergeState
  /-- Events since the last critical version, in topological order. -/
  recent : EventGraph
  /-- IDs of events before the last critical version (forgotten history). -/
  base : List EventId
  /-- The current prepare version, without `base`. -/
  version : List EventId
  deriving Repr

def emptyOptContext : OptContext :=
  { merge := emptyMergeState, recent := [], base := [], version := [] }

/-- The target prepare version for `e`, without forgotten IDs. -/
def optTarget (G : EventGraph) (c : OptContext) (e : Event) : List EventId :=
  (parentVersionIds G e).filter (fun x => !c.base.contains x)

/-- Prepare for `e`, planning retreat/advance over `recent` only. -/
def optPrepare (G : EventGraph) (c : OptContext) (e : Event) : Option MergeState :=
  if (optTarget G c e).all (fun id => c.recent.any (fun r => r.id == id)) then
    changePrepareVersion c.merge c.recent c.version (optTarget G c e)
  else none

/-- One optimized replay step. -/
def optStep (G : EventGraph) (c : OptContext) (e : Event) : Option OptContext := do
  let prepared <- optPrepare G c e
  let merged <- applyNewEvent prepared e
  return { merge := merged, recent := c.recent ++ [e], base := c.base,
           version := e.id :: optTarget G c e }

/-- Forget the event history at a critical version. -/
def clearHistory (c : OptContext) : OptContext :=
  { c with recent := [], base := c.base ++ c.recent.map Event.id, version := [] }

/-- Walk the schedule, clearing history at every critical version. -/
def optWalk (G : EventGraph) : EventGraph → EventGraph → OptContext → Option OptContext
  | _, [], c => some c
  | done, e :: rest, c => do
      let c' <- optStep G c e
      let c'' := if criticalAfter G done e rest then clearHistory c' else c'
      optWalk G (done ++ [e]) rest c''

def replayOptState (G : EventGraph) : Option MergeState := do
  let schedule <- topologicalEvents G
  let c <- optWalk G [] schedule emptyOptContext
  return c.merge

def replayOptTagged (G : EventGraph) : Option (List (EventId × Char)) :=
  (replayOptState G).map (fun s => effectTaggedDocument s.items)

def replayOpt (G : EventGraph) : Option Document :=
  (replayOptState G).map (fun s => effectText s.items)

/-! ## Cheaper critical-version detection

`criticalAfterFast` replaces the second condition by "`e` is in every later
event's causal past". On structurally valid graphs it is equal to
`criticalAfter` (`criticalAfterFast_eq`, by transitivity of causal pasts), and
`replayOptFastState = replayEgWalkerState` (`optimized_fast_eq`). -/

def criticalAfterFast (G : EventGraph) (done : EventGraph) (e : Event) (rest : EventGraph) : Bool :=
  let V := e.id :: parentVersionIds G e
  (done ++ [e]).all (fun x => V.contains x.id) &&
    rest.all (fun f => (parentVersionIds G f).contains e.id)

def optWalkFast (G : EventGraph) : EventGraph → EventGraph → OptContext → Option OptContext
  | _, [], c => some c
  | done, e :: rest, c => do
      let c' <- optStep G c e
      let c'' := if criticalAfterFast G done e rest then clearHistory c' else c'
      optWalkFast G (done ++ [e]) rest c''

def replayOptFastState (G : EventGraph) : Option MergeState := do
  let schedule <- topologicalEvents G
  let c <- optWalkFast G [] schedule emptyOptContext
  return c.merge

def replayOptFast (G : EventGraph) : Option Document :=
  (replayOptFastState G).map (fun s => effectText s.items)

def replayOptFastTagged (G : EventGraph) : Option (List (EventId × Char)) :=
  (replayOptFastState G).map (fun s => effectTaggedDocument s.items)

/-- `optWalkFast` with every event's parent version computed once up front.
    The schedule entries carry `parentVersionIds G f`. -/
def optWalkMemo (G : EventGraph) : EventGraph → List (Event × List EventId) → OptContext →
    Option OptContext
  | _, [], c => some c
  | done, (e, Ve) :: rest, c => do
      let c' <- optStep G c e
      let crit := (done ++ [e]).all (fun x => (e.id :: Ve).contains x.id) &&
        rest.all (fun p => p.2.contains e.id)
      let c'' := if crit then clearHistory c' else c'
      optWalkMemo G (done ++ [e]) rest c''

def replayOptMemoState (G : EventGraph) : Option MergeState := do
  let schedule <- topologicalEvents G
  let c <- optWalkMemo G [] (schedule.map (fun f => (f, parentVersionIds G f))) emptyOptContext
  return c.merge

def replayOptMemo (G : EventGraph) : Option Document :=
  (replayOptMemoState G).map (fun s => effectText s.items)

/-- Number of critical versions the optimized walk clears at (diagnostics). -/
def criticalCount (G : EventGraph) : Nat := Id.run do
  let some sch := topologicalEvents G | return 0
  let mut n := 0
  for k in [0:sch.length] do
    match sch[k]? with
    | some e => if criticalAfter G (sch.take k) e (sch.drop (k + 1)) then n := n + 1
    | none => pure ()
  return n

end EgWalker
