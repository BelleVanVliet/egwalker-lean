import EgWalker

/-!
# Differential check of the full-clearing executable (TESTING, not proof)

The proofs are `cleared_document_eq'` and `fullClearing_document_eq`
(`Proofs/Clearing/FullClearing*.lean`). This compares, on random concurrent graphs:

* `replayFullClearing` (clears every tombstone at the last critical version)
  with the basic replay;
* `replayClearedAt G (k+1)` with the basic replay at **every** critical
  position `k` detected by `criticalAfter`.

It also counts clearings after which a later insertion was concurrent with an
earlier post-critical insertion (outside the older insertion-ordered theorem).

Run: `lake env lean --run validation/optimization/FullClearingCheck.lean [graphs] [events] [seed]`.
-/

open EgWalker

structure Rng where
  s : Nat

def Rng.next (r : Rng) (bound : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (if bound == 0 then 0 else (s / 65536) % bound, ⟨s⟩)

def pastOf (g : EventGraph) (parents : List EventId) : EventGraph :=
  let ids := causalClosureIds g parents
  g.filter (fun x => ids.contains x.id)

def genGraph (r0 : Rng) (n syncEvery : Nat) : EventGraph × Rng := Id.run do
  let mut r := r0
  let mut g : EventGraph := []
  let mut seqs : Array Nat := #[0, 0, 0]
  let mut lastOf : Array (Option EventId) := #[none, none, none]
  for _ in [0:n] do
    let (rep, r1) := r.next 3; r := r1
    let (sync, rs) := r.next syncEvery; r := rs
    let mut ps : List EventId := (lastOf[rep]!).toList
    if sync == 0 then
      ps := g.map Event.id
    else
      let (k, r2) := r.next 2; r := r2
      for _ in [0:k] do
        if g.length > 0 then
          let (i, r3) := r.next g.length; r := r3
          let pid := (g[i]?.map Event.id).getD ⟨0, 0⟩
          if !ps.contains pid then ps := pid :: ps
    let docLen := match replayEgWalkerTagged (pastOf g ps) with
      | some d => d.length
      | none => 0
    let (choice, r4) := r.next 3; r := r4
    let (idxRaw, r5) := r.next (docLen + 1); r := r5
    let (cRaw, r6) := r.next 26; r := r6
    let c := Char.ofNat (97 + cRaw)
    let op : EditOp :=
      if choice == 0 && docLen > 0 then .delete (idxRaw % docLen)
      else .insert idxRaw c
    let id : EventId := { replica := rep + 1, seq := seqs[rep]! }
    seqs := seqs.set! rep (seqs[rep]! + 1)
    if sync == 0 then
      lastOf := #[some id, some id, some id]
    else
      lastOf := lastOf.set! rep (some id)
    g := g ++ [{ id, parents := ps, op }]
  return (g, r)

def doc (s : Option MergeState) : Option (List (EventId × Char)) :=
  s.map (fun st => effectTaggedDocument st.items)

def main (args : List String) : IO Unit := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let seed := (args[2]? >>= String.toNat?).getD 7
  let mut r : Rng := ⟨seed⟩
  let mut points := 0
  let mut concPoints := 0
  let mut mismatch := 0
  let mut execMismatch := 0
  let mut execCleared := 0
  for _ in [0:graphs] do
    let (g, r') := genGraph r events 5; r := r'
    let basic := doc (replayEgWalkerState g)
    if doc (replayFullClearing g) != basic then execMismatch := execMismatch + 1
    match topologicalEvents g with
    | none => pure ()
    | some sch =>
        if lastCriticalPoint g sch > 0 then execCleared := execCleared + 1
        for k in [0:sch.length] do
          if criticalAt g sch k then
            points := points + 1
            if !insertOrderedFrom g sch (k + 1) then concPoints := concPoints + 1
            if doc (replayClearedAt g (k + 1)) != basic then mismatch := mismatch + 1
  IO.println s!"graphs {graphs}, events {events}, seed {seed}"
  IO.println s!"replayFullClearing: {execCleared} graphs cleared at a point > 0, {execMismatch} document mismatches"
  IO.println s!"critical points {points} ({concPoints} with concurrent later insertions), {mismatch} document mismatches"
