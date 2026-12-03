import EgWalker

/-!
# Randomized check of metadata-adjusting tombstone clearing (TESTING, not proof)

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

/-- Drop tombstones; the first kept record after a run of tombstones takes the
    `originLeft` of the run's first tombstone. Also returns the map `ψ` from each
    run-initial tombstone to that kept record. -/
def clearAdj (s : MergeState) : MergeState × List (EventId × Option EventId) := Id.run do
  let mut out : MergeItems := []
  let mut pending : Option MergeItem := none
  let mut psi : List (EventId × Option EventId) := []
  for x in s.items do
    if x.effectVisible then
      match pending with
      | some d =>
          out := out ++ [{ x with originLeft := d.originLeft }]
          psi := psi ++ [(d.id, some x.id)]
      | none => out := out ++ [x]
      pending := none
    else
      if pending.isNone then pending := some x
  match pending with
  | some d => psi := psi ++ [(d.id, none)]
  | none => pure ()
  let kept := out
  return ({ items := kept, deletions := s.deletions.filter (fun d => kept.any (·.id == d.targetId)) }, psi)

def psiApply (psi : List (EventId × Option EventId)) (r : Option EventId) : Option EventId :=
  match r with
  | some x => match psi.find? (·.1 == x) with | some (_, y) => y | none => some x
  | none => none

/-- Returns (orderMismatches, rpMismatches, docMismatch). -/
def checkAt (g sch : EventGraph) (k : Nat) : Option (Nat × Nat × Bool) := do
  let pre := sch.take k
  let c00 <- pre.foldlM (replayOneEvent g) emptyReplayContext
  let V := pre.map Event.id
  let moved <- changePrepareVersion c00.merge c00.applied c00.prepareVersion V
  let c0 : ReplayContext := { c00 with merge := moved, prepareVersion := V }
  let oldTomb := (c0.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id
  let oldIds := pre.map Event.id
  let (cm, psi) := clearAdj c0.merge
  let mut b := c0
  let mut c : ReplayContext := { c0 with merge := cm }
  let mut ord := 0
  let mut rp := 0
  for e in sch.drop k do
    b <- replayOneEvent g b e
    c <- replayOneEvent g c e
    let bk := b.merge.items.filter (fun x => !oldTomb.contains x.id)
    if bk.map MergeItem.id != c.merge.items.map MergeItem.id then ord := ord + 1
    for x in c.merge.items do
      if !oldIds.contains x.id then
        match bk.find? (·.id == x.id) with
        | some y => if psiApply psi y.rightParent != x.rightParent then rp := rp + 1
        | none => rp := rp + 1
  return (ord, rp, effectTaggedDocument b.merge.items != effectTaggedDocument c.merge.items)

def main (args : List String) : IO UInt32 := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨20261127⟩
  let mut tested := 0
  let mut fo := 0
  let mut fr := 0
  let mut fd := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (se, r1') := r.next 4; r := r1'
    let (g, r2) := genGraph r (nRaw + 2) (se + 3); r := r2
    let some sch := topologicalEvents g | continue
    for k in [1:sch.length] do
      if isCritical g (sch.take k) (sch.drop k) then
        match checkAt g sch k with
        | some (o, p, d) =>
            tested := tested + 1
            fo := fo + o
            fr := fr + p
            if d then fd := fd + 1
        | none => fd := fd + 1
  IO.println s!"critical prefixes {tested}: record-order mismatches {fo}, rightParent-correspondence mismatches {fr}, document mismatches {fd}"
  return if fo + fr + fd == 0 then 0 else 1
