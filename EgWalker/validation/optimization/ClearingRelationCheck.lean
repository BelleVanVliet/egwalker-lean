import EgWalker

/-!
# Is full clearing an exact simulation up to `rightParent`? (TESTING, not proof)

Checks the relation used in `Proofs/Clearing/SequentialClearing.lean` and
`Proofs/Clearing/InsertSequentialClearing.lean` on general (concurrent) continuations.
Run: `lake env lean --run validation/optimization/ClearingRelationCheck.lean [graphs] [events]`.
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


def eraseRP' (x : MergeItem) : MergeItem := { x with rightParent := none }

/-- Run basic and fully cleared replays side by side after critical prefix `k`;
    count steps where the cleared items differ from the basic items with old
    tombstones removed, up to `rightParent`. Also count insertion steps whose
    scan meets a prepare-invisible record (non-trivial scans). -/
def checkRel (g sch : EventGraph) (k : Nat) : Option (Nat × Nat × Nat) := do
  let c0 <- (sch.take k).foldlM (replayOneEvent g) emptyReplayContext
  let T := (c0.merge.items.filter (fun x => !x.effectVisible)).map MergeItem.id
  let mut b := c0
  let mut c : ReplayContext := { c0 with merge := clearTombstones c0.merge }
  let mut bad := 0
  let mut steps := 0
  let mut nontriv := 0
  for e in sch.drop k do
    match e.op with
    | .insert _ _ =>
        let P <- prepareForEvent b.merge g b.applied b.prepareVersion e
        if P.items.any (fun x => x.prepareCount == 0) then nontriv := nontriv + 1
    | .delete _ => pure ()
    b <- replayOneEvent g b e
    match replayOneEvent g c e with
    | some c' => c := c'
    | none => bad := bad + 1000
    steps := steps + 1
    let lhs := c.merge.items.map eraseRP'
    let rhs := (b.merge.items.filter (fun x => !T.contains x.id)).map eraseRP'
    if lhs.map (fun x => (x.id, x.prepareCount, x.effectVisible, x.originLeft)) !=
       rhs.map (fun x => (x.id, x.prepareCount, x.effectVisible, x.originLeft)) then bad := bad + 1
  return (bad, steps, nontriv)

def main (args : List String) : IO UInt32 := do
  let graphs := (args[0]? >>= String.toNat?).getD 300
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨20261127⟩
  let mut tested := 0
  let mut bad := 0
  let mut steps := 0
  let mut nt := 0
  let mut badPrefixes := 0
  let mut docBad := 0
  let mut failC := 0
  let mut shown := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (se, r1') := r.next 4; r := r1'
    let (g, r2) := genGraph r (nRaw + 2) (se + 3); r := r2
    let some sch := topologicalEvents g | continue
    for k in [1:sch.length] do
      let hb := match (sch.take k).foldlM (replayOneEvent g) emptyReplayContext with
        | some c => (sch.take k).all (fun x => c.prepareVersion.contains x.id)
        | none => false
      if isCritical g (sch.take k) (sch.drop k) && (hb || args[2]? == some "hfut-only") then
        match checkRel g sch k with
        | some (a, b, c) =>
            tested := tested + 1; bad := bad + a; steps := steps + b; nt := nt + c
            if a > 0 then badPrefixes := badPrefixes + 1
            let basic := replayEgWalkerTagged g
            match replayClearedAt g k with
            | none =>
                failC := failC + 1
                if args[2]? == some "hfut-only" && g.length ≤ 6 && shown == 0 then
                  shown := 1
                  IO.println s!"CLEARED FAILS k={k}: {reprStr g}"
            | some cs =>
                if some (effectTaggedDocument cs.items) != basic then
                  docBad := docBad + 1
                  if shown == 0 then
                    shown := 1
                    IO.println s!"DOC MISMATCH k={k}: {reprStr g}"
        | none => pure ()
  IO.println s!"critical prefixes {tested}, post steps {steps}, non-trivial insertion scans {nt}; steps violating the up-to-rightParent relation {bad} (in {badPrefixes} prefixes); replayClearedAt fails {failC}, document mismatches {docBad}"
  return 0
