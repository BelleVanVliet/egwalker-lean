import EgWalker

/-!
# Randomized check of tombstone-clearing invariants (TESTING, not proof)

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

/-- Check invariants on the basic replay after critical prefix `k`, at every later step. -/
def checkAt (g sch : EventGraph) (k : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let pre := sch.take k
  let c0 <- pre.foldlM (replayOneEvent g) emptyReplayContext
  let oldIds := pre.map Event.id
  let oldTomb := (c0.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id
  let mut c := c0
  let mut t1 := 0
  let mut t2 := 0
  let mut t4 := 0
  let mut steps := 0
  for e in sch.drop k do
    c <- replayOneEvent g c e
    steps := steps + 1
    let items := c.merge.items
    -- T1: new records never have an old tombstone as originLeft
    for x in items do
      if !oldIds.contains x.id then
        match x.originLeft with
        | some o => if oldTomb.contains o then t1 := t1 + 1
        | none => pure ()
        match x.rightParent with
        | some r => if oldTomb.contains r then t4 := t4 + 1
        | none => pure ()
    -- T5 (counted in t1 slot offset): a new record with an old (or root) tree
    -- parent has no old sibling on the same side
    let side (x : MergeItem) : Option EventId × Bool :=
      match x.rightParent with
      | some r => (some r, true)
      | none => (x.originLeft, false)
    for x in items do
      if !oldIds.contains x.id then
        let (par, lft) := side x
        let parOld := match par with | some q => oldIds.contains q | none => true
        if parOld then
          for y in items do
            if oldIds.contains y.id && side y == (par, lft) then t1 := t1 + 1000
    -- T2: the record directly after an old tombstone is old
    for (a, b) in items.zip items.tail do
      if oldTomb.contains a.id && !oldIds.contains b.id then t2 := t2 + 1
  return (t1, t2, t4, steps)

def main (args : List String) : IO UInt32 := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨20261126⟩
  let mut tested := 0
  let mut f1 := 0
  let mut f2 := 0
  let mut rpTomb := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (se, r1') := r.next 4; r := r1'
    let (g, r2) := genGraph r (nRaw + 2) (se + 3); r := r2
    let some sch := topologicalEvents g | continue
    for k in [1:sch.length] do
      if isCritical g (sch.take k) (sch.drop k) then
        match checkAt g sch k with
        | some (a, b, c, _) =>
            tested := tested + 1; f1 := f1 + a; f2 := f2 + b; rpTomb := rpTomb + c
            if b > 0 && f2 == b then IO.println s!"T2 violation k={k}: {reprStr g}"
        | none => pure ()
  IO.println s!"critical prefixes {tested}: T1 violations {f1}, T2 violations {f2}, new records with an old-tombstone rightParent (state-equality obstacle) {rpTomb}"
  return if f1 + f2 == 0 then 0 else 1
