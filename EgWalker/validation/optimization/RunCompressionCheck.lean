import EgWalker

/-!
# Randomized check of tombstone-run compression (TESTING, not proof)

For random graphs with periodic synchronising events (which create critical
versions), and every critical prefix of the schedule, compare the final
tagged document of the basic replay with three clearing variants applied at
the critical point (after moving the prepare state to the full version):

* `keep`  : keep all records, only restart the event history (bookkeeping);
* `tomb`  : additionally drop all tombstones (effect-invisible records);
* `reset` : drop tombstones and erase the metadata of the remaining records.

Run: `lake env lean --run validation/optimization/ClearingCheck.lean [graphs] [events]`.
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

/-- Random graph on 3 replicas; with probability 1/`syncEvery` an event merges
    everything and becomes every replica's latest event (a critical version). -/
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


def isCritical (g : EventGraph) (pre post : EventGraph) : Bool :=
  post.all (fun e => let V := parentVersionIds g e; pre.all (fun x => V.contains x.id))

/-- Keep only the first tombstone of every maximal run of tombstones. -/
def compressRuns (items : MergeItems) : MergeItems :=
  (items.zip (none :: items.map some)).filterMap (fun (x, prev) =>
    match prev with
    | some p => if !x.effectVisible && !p.effectVisible then none else some x
    | none => some x)

/-- Returns (state mismatches, document mismatch, tombstones before, after). -/
def checkAt (g sch : EventGraph) (k : Nat) : Option (Nat × Bool × Nat × Nat) := do
  let pre := sch.take k
  let c00 <- pre.foldlM (replayOneEvent g) emptyReplayContext
  let V := pre.map Event.id
  let moved <- changePrepareVersion c00.merge c00.applied c00.prepareVersion V
  let c0 : ReplayContext := { c00 with merge := moved, prepareVersion := V }
  let kept := compressRuns c0.merge.items
  let removed := (c0.merge.items.filter (fun x => !kept.contains x)).map MergeItem.id
  let mut b := c0
  let mut c : ReplayContext := { c0 with merge := { c0.merge with items := kept } }
  let mut bad := 0
  for e in sch.drop k do
    b <- replayOneEvent g b e
    c <- replayOneEvent g c e
    if b.merge.items.filter (fun x => !removed.contains x.id) != c.merge.items then bad := bad + 1
  let tb := (c0.merge.items.filter (fun x => !x.effectVisible)).length
  let tc := (kept.filter (fun x => !x.effectVisible)).length
  return (bad, effectTaggedDocument b.merge.items != effectTaggedDocument c.merge.items, tb, tc)

/-- The verified executable `replayCompressedAt` at every detected critical
    version (`criticalAfter`), compared with the basic replay. -/
def checkExecutable (g : EventGraph) : Nat × Nat := Id.run do
  let some sch := topologicalEvents g | return (0, 0)
  let basic := replayEgWalkerTagged g
  let mut tested := 0
  let mut bad := 0
  for k in [0:sch.length] do
    match sch[k]? with
    | some e =>
        if criticalAfter g (sch.take k) e (sch.drop (k + 1)) then
          tested := tested + 1
          if (replayCompressedAt g (k + 1)).map (fun s => effectTaggedDocument s.items) != basic then
            bad := bad + 1
    | none => pure ()
  return (tested, bad)

def main (args : List String) : IO UInt32 := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨20261128⟩
  let mut tested := 0
  let mut fs := 0
  let mut fd := 0
  let mut tb := 0
  let mut tc := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (se, r1') := r.next 4; r := r1'
    let (g, r2) := genGraph r (nRaw + 2) (se + 3); r := r2
    let some sch := topologicalEvents g | continue
    for k in [1:sch.length] do
      if isCritical g (sch.take k) (sch.drop k) then
        match checkAt g sch k with
        | some (s, d, a, b) =>
            tested := tested + 1
            fs := fs + s
            tb := tb + a
            tc := tc + b
            if d then fd := fd + 1
        | none => fd := fd + 1
  IO.println s!"critical prefixes {tested}: exact-state mismatches {fs}, document mismatches {fd}; tombstones {tb} -> {tc} after compression"
  -- the verified executable at detected critical versions
  let mut r2 : Rng := ⟨20261130⟩
  let mut et := 0
  let mut eb := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r2.next events; r2 := r1
    let (se, r1') := r2.next 4; r2 := r1'
    let (g, r3) := genGraph r2 (nRaw + 2) (se + 3); r2 := r3
    let (t, b) := checkExecutable g
    et := et + t
    eb := eb + b
  IO.println s!"replayCompressedAt at {et} detected critical versions: {eb} document mismatches"
  -- online compression after every critical version
  let mut r4 : Rng := ⟨20261127⟩
  let mut on := 0
  let mut onBad := 0
  let mut tombBasic := 0
  let mut tombOnline := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r4.next events; r4 := r1
    let (se, r1') := r4.next 4; r4 := r1'
    let (g, r3) := genGraph r4 (nRaw + 2) (se + 3); r4 := r3
    on := on + 1
    match replayCompressedOnline g, replayEgWalkerState g with
    | some so, some sb =>
        if effectTaggedDocument so.items != effectTaggedDocument sb.items then onBad := onBad + 1
        tombBasic := tombBasic + (sb.items.filter (fun x => !x.effectVisible)).length
        tombOnline := tombOnline + (so.items.filter (fun x => !x.effectVisible)).length
    | none, none => pure ()
    | _, _ => onBad := onBad + 1
  IO.println s!"replayCompressedOnline on {on} graphs: {onBad} mismatches; final tombstones {tombBasic} -> {tombOnline}"
  fs := fs + onBad
  fs := fs + eb
  return if fs + fd == 0 then 0 else 1
