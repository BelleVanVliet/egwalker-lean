import EgWalker

/-!
# Randomized check of the full-clearing right-parent condition C1 (TESTING, not proof)

See PROOF_AUDIT.md ("Open: full tombstone clearing"). Run:
`lake env lean --run validation/optimization/ClearingC1Check.lean [graphs] [events]`.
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


/-- For every later insertion whose first present record `p` after the gap is
    an old tombstone, let `r` be the first non-tombstone record after `p` (none
    for a trailing run). Count the cases, the C1 violations
    `(p.originLeft == L) != (r.originLeft == L)`, and violations where some
    prepare-invisible record before `p` has `originLeft = L` (a sibling that the
    scan compares against). -/
def checkC1 (g sch : EventGraph) (k : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let pre := sch.take k
  let c0 <- pre.foldlM (replayOneEvent g) emptyReplayContext
  let oldTomb := (c0.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id
  let mut c := c0
  let mut cases := 0
  let mut viol := 0
  let mut violSib := 0
  let mut trailing := 0
  let mut violRes := 0
  let resolve : Option EventId → Option EventId := fun w => Id.run do
    let mut cur := w
    for _ in [0:c0.merge.items.length + 1] do
      match cur with
      | some t =>
          if oldTomb.contains t then
            cur := ((c0.merge.items.find? (fun x => x.id == t)).map MergeItem.originLeft).join
      | none => pure ()
    return cur
  for e in sch.drop k do
    match e.op with
    | .insert i _ =>
        let P <- prepareForEvent c.merge g c.applied c.prepareVersion e
        let items := P.items
        let gap <- prepareGapIndex items i
        let left := if gap == 0 then none else (items[gap - 1]?).map MergeItem.id
        let rest := items.drop gap
        match rest.findIdx? (fun x => x.prepareCount > 0) with
        | some pi =>
          match rest[pi]? with
          | none => pure ()
          | some p =>
            if oldTomb.contains p.id then
              cases := cases + 1
              let after := rest.drop (pi + 1)
              let rc := match after.find? (fun x => !oldTomb.contains x.id) with
                | some r => r.originLeft == left
                | none => false
              if after.find? (fun x => !oldTomb.contains x.id) == none then trailing := trailing + 1
              let rcRes := match after.find? (fun x => !oldTomb.contains x.id) with
                | some r => resolve r.originLeft == left
                | none => false
              if (p.originLeft == left) != rcRes && after.any (fun x => !oldTomb.contains x.id) then
                violRes := violRes + 1
              if (p.originLeft == left) != rc then
                viol := viol + 1
                if (rest.take pi).any (fun o => o.originLeft == left) then violSib := violSib + 1
        | none => pure ()
    | .delete _ => pure ()
    c <- replayOneEvent g c e
  return (cases, viol, violSib, trailing * 100000 + violRes)

def main (args : List String) : IO UInt32 := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨20261126⟩
  let mut tested := 0
  let mut cs := 0
  let mut vs := 0
  let mut ss := 0
  let mut tr := 0
  let mut rs := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (se, r1') := r.next 4; r := r1'
    let (g, r2) := genGraph r (nRaw + 2) (se + 3); r := r2
    let some sch := topologicalEvents g | continue
    for k in [1:sch.length] do
      if isCritical g (sch.take k) (sch.drop k) then
        match checkC1 g sch k with
        | some (a, b, c, d) =>
            tested := tested + 1; cs := cs + a; vs := vs + b; ss := ss + c; tr := tr + d / 100000
            rs := rs + d % 100000
        | none => pure ()
  IO.println s!"critical prefixes {tested}: insertions whose first present record is an old tombstone {cs} (trailing runs {tr}); C1 violations {vs}, of which with a same-origin candidate {ss}; non-trailing violations of the originLeft-resolved variant {rs}"
  return 0
