import EgWalker

/-
# Randomized executable checks of the proof obligations

This is TESTING, not proof. For small pseudo-random concurrent event graphs it
checks, on the real executable (`replayEgWalkerState`):

* (S)  replay succeeds on graphs generated with valid indices;
* (A)  the prepare-count invariant `PrepareStateMatchesVersion` after every
       `prepareForEvent` and every `applyNewEvent` of the actual walk;
* (A') observable reconstruction: the prepare-visible tagged document before
       each event equals the effect document of replaying its causal past;
* (B)  restriction: replaying any local history yields exactly the full
       replay's record list filtered to that history's IDs;
* the three `StrongListSpec` conjuncts, using as the global order the
  position of each insertion in the full replay's final record list.

Run with `lake env lean --run validation/spec_check/SpecCheck.lean [graphs] [events]`.
-/

open EgWalker

/-- Deterministic linear congruential generator. -/
structure Rng where
  s : Nat

def Rng.next (r : Rng) (bound : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (if bound == 0 then 0 else (s / 65536) % bound, ⟨s⟩)

/-- Executable causal past of `e` within `g` (in input order). -/
def pastOf (g : EventGraph) (parents : List EventId) : EventGraph :=
  let ids := causalClosureIds g parents
  g.filter (fun x => ids.contains x.id)

def localHist (g : EventGraph) (e : Event) : EventGraph :=
  e :: pastOf g e.parents

def tagged (g : EventGraph) : Option (List (EventId × Char)) := replayEgWalkerTagged g

/-- Generate a random valid graph with up to `n` events on 3 replicas. -/
def genGraph (r0 : Rng) (n : Nat) : EventGraph × Rng := Id.run do
  let mut r := r0
  let mut g : EventGraph := []
  let mut seqs : Array Nat := #[0, 0, 0]
  -- each replica's latest own event, to keep per-replica causal chains
  let mut lastOf : Array (Option EventId) := #[none, none, none]
  for _ in [0:n] do
    let (rep, r1) := r.next 3; r := r1
    -- parents: own last event plus (sometimes) one or two random earlier events
    let mut ps : List EventId := (lastOf[rep]!).toList
    let (k, r2) := r.next 3; r := r2
    for _ in [0:k] do
      if g.length > 0 then
        let (i, r3) := r.next g.length; r := r3
        let pid := (g[i]?.map Event.id).getD ⟨0, 0⟩
        if !ps.contains pid then ps := pid :: ps
    -- reduce to the frontier (drop parents that are ancestors of others)
    -- usually reduce to the frontier; sometimes keep redundant ancestors and
    -- duplicate a parent, since RestrictionLaw quantifies over all valid graphs
    let (mode, rm) := r.next 4; r := rm
    let ps' := if mode == 0 then ps ++ ps.take 1
      else if mode == 1 then ps
      else ps.filter (fun p => !(ps.any (fun q => q != p &&
        (causalClosureIds g [q]).contains p)))
    let docLen := match tagged (pastOf g ps') with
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
    lastOf := lastOf.set! rep (some id)
    g := g ++ [{ id, parents := ps', op }]
  return (g, r)

/-- Check the count invariant (A) and observable reconstruction (A') along the walk. -/
def checkWalk (g : EventGraph) : Except String Unit := do
  let some schedule := topologicalEvents g | throw "schedule failed"
  let mut ctx := emptyReplayContext
  for e in schedule do
    let target := parentVersionIds g e
    let some prepared := prepareForEvent ctx.merge g ctx.applied ctx.prepareVersion e
      | throw s!"prepareForEvent failed at {reprStr e.id}"
    for it in prepared.items do
      if it.prepareCount != expectedPrepareCount prepared target it then
        throw s!"(A) prepare count wrong before {reprStr e.id} for item {reprStr it.id}"
    let some pastDoc := tagged (pastOf g e.parents)
      | throw s!"(S) replay of causal past of {reprStr e.id} failed"
    if prepareTaggedDocument prepared.items != pastDoc then
      throw s!"(A') prepare doc ≠ replay of causal past at {reprStr e.id}"
    let some merged := applyNewEvent prepared e
      | throw s!"applyNewEvent failed at {reprStr e.id}"
    for it in merged.items do
      if it.prepareCount != expectedPrepareCount merged (e.id :: target) it then
        throw s!"(A) count wrong after applying {reprStr e.id}"
    ctx := { merge := merged, applied := ctx.applied ++ [e],
             prepareVersion := e.id :: target }

/-- Elements deleted (per the spec's `Deletes`) in history `h`. -/
def deletedIn (h : EventGraph) : Except String (List (EventId × Char)) := do
  let mut out := []
  for e in h do
    match e.op with
    | .delete i =>
        let some d := tagged (pastOf h e.parents) | throw "(S) sub-replay failed"
        match d[i]? with
        | some x => out := x :: out
        | none => throw "invalid delete index in sub-replay"
    | .insert _ _ => pure ()
  return out

def checkSpec (g : EventGraph) : Except String Unit := do
  let some full := replayEgWalkerState g | throw "(S) full replay failed"
  let orderIds := full.items.map MergeItem.id
  let pos (id : EventId) : Nat := (orderIds.findIdx? (· == id)).getD 1000000
  for e in g do
    let h := localHist g e
    let some st := replayEgWalkerState h | throw s!"(S) local replay failed at {reprStr e.id}"
    let hids := h.map Event.id
    -- (B) restriction
    if st.items.map MergeItem.id != orderIds.filter (fun i => hids.contains i) then
      throw s!"(B) restriction fails for local history of {reprStr e.id}"
    let doc := effectTaggedDocument st.items
    -- RespectsListOrder
    let ps := doc.map (fun x => pos x.1)
    if !(ps.zip ps.tail).all (fun (a, b) => a < b) then
      throw s!"RespectsListOrder fails at {reprStr e.id}"
    -- CorrectInsertionPosition
    match e.op with
    | .insert i c => if doc[i]? != some (e.id, c) then
        throw s!"CorrectInsertionPosition fails at {reprStr e.id}"
    | .delete _ => pure ()
    -- CorrectElements
    let dels ← deletedIn h
    let expected := (h.filterMap (fun x => match x.op with
      | .insert _ c => some (x.id, c) | .delete _ => none)).filter
        (fun x => !dels.contains x)
    if !(expected.all (doc.contains ·) && doc.all (expected.contains ·)) then
      throw s!"CorrectElements fails at {reprStr e.id}"

/-- (B-full) For a random causally closed subset `Y` of `g` (the causal past of
    a random frontier), check the exact `RestrictionLaw` relation: item records
    (id, value) in order, and deletion records restricted to `Y`. -/
def checkRestriction (g : EventGraph) (r0 : Rng) : Except String Rng := do
  let mut r := r0
  let mut frontier : List EventId := []
  for e in g do
    let (b, r1) := r.next 3; r := r1
    if b == 0 then frontier := e.id :: frontier
  let y := pastOf g frontier
  let some sx := replayEgWalkerState g | throw "(S) full replay failed"
  let some sy := replayEgWalkerState y | throw "(S) subset replay failed"
  let yids := y.map Event.id
  let proj := fun (x : MergeItem) => (x.id, x.value)
  if sy.items.map proj != (sx.items.filter (fun x => yids.contains x.id)).map proj then
    throw "(B) item restriction fails on random closed subset"
  let dx := (sx.deletions.filter (fun d => yids.contains d.deletionId)).map
    (fun d => (d.deletionId, d.targetId))
  let dy := sy.deletions.map (fun d => (d.deletionId, d.targetId))
  if !(dx.all (dy.contains ·) && dy.all (dx.contains ·) && dx.length == dy.length) then
    throw "(B) deletion-record restriction fails on random closed subset"
  return r

/-- A random topological order of `g` (random choice among ready events). -/
def randomTopo (g : EventGraph) (r0 : Rng) : EventGraph × Rng := Id.run do
  let mut r := r0
  let mut done : EventGraph := []
  for _ in [0:g.length] do
    let ready := g.filter (fun e => readyAfter done e)
    if ready.length == 0 then break
    let (k, r1) := r.next ready.length; r := r1
    match ready[k]? with
    | some e => done := done ++ [e]
    | none => pure ()
  return (done, r)

def coreOf (x : MergeItem) := (x.id, x.value, x.effectVisible, x.originLeft, x.rightParent)

/-- (SI) Replaying along a random topological order gives the same record cores
    (all fields but counts) and the same deletion-record set as the scheduler. -/
def checkOrderIndependence (g : EventGraph) (r0 : Rng) : Except String Rng := do
  let some sch := topologicalEvents g | throw "schedule failed"
  let (t, r) := randomTopo g r0
  let some c1 := sch.foldlM (replayOneEvent g) emptyReplayContext | throw "(S) replay failed"
  let some c2 := t.foldlM (replayOneEvent g) emptyReplayContext
    | throw "(SI) replay along a random topological order failed"
  if c1.merge.items.map coreOf != c2.merge.items.map coreOf then
    throw "(SI) record cores differ between topological orders"
  let d1 := c1.merge.deletions.map (fun d => (d.deletionId, d.targetId))
  let d2 := c2.merge.deletions.map (fun d => (d.deletionId, d.targetId))
  if !(d1.all (d2.contains ·) && d2.all (d1.contains ·)) then
    throw "(SI) deletion records differ between topological orders"
  return r


/-!
# Empirical check: every reachable record list is a Fugue-tree in-order traversal

TESTING, not proof. Tree interpretation of record metadata: a record with
`rightParent = some r` is a *left child* of `r`; otherwise it is a *right child*
of its `originLeft` (or of the root). In-order traversal: left children (by
`eventIdLess`, ascending), node, right children (ascending). For every
intermediate state of replays along random topological orders, the record list
must equal the traversal.

Run: `lake env lean --run validation/spec_check/TreeOrderCheck.lean 2000 18`
-/
/-- Children of a node `p` (none = root) in the Fugue-tree interpretation. -/
def leftChildren (items : MergeItems) (p : Option EventId) : MergeItems :=
  match p with
  | none => []
  | some r => items.filter (fun x => x.rightParent == some r)
def rightChildren (items : MergeItems) (p : Option EventId) : MergeItems :=
  items.filter (fun x => x.rightParent == none && x.originLeft == p)

def sortById (asc : Bool) (l : MergeItems) : MergeItems :=
  let lt := fun (a b : MergeItem) => if asc then eventIdLess a.id b.id else eventIdLess b.id a.id
  l.foldr (fun x acc =>
    let (before, after) := acc.span (fun y => lt y x)
    before ++ x :: after) []

/-- In-order traversal: left children, node, right children (with fuel). -/
def traverse (items : MergeItems) (lasc rasc : Bool) : Nat → Option EventId → List EventId
  | 0, _ => []
  | fuel+1, p =>
      let ls := sortById lasc (leftChildren items p)
      let rs := sortById rasc (rightChildren items p)
      (ls.flatMap (fun c => traverse items lasc rasc fuel (some c.id))) ++
        (match p with | some r => [r] | none => []) ++
        (rs.flatMap (fun c => traverse items lasc rasc fuel (some c.id)))

def main (args : List String) : IO Unit := do
  let graphs := (args[0]? >>= String.toNat?).getD 1000
  let events := (args[1]? >>= String.toNat?).getD 14
  let mut r : Rng := ⟨77⟩
  let mut states := 0
  let mut bad := 0
  for _ in [0:graphs] do
    let (nRaw, r1) := r.next events; r := r1
    let (g, r2) := genGraph r (nRaw + 1); r := r2
    let (t, r3) := randomTopo g r; r := r3
    let mut ctx := emptyReplayContext
    for e in t do
      match replayOneEvent g ctx e with
      | none => break
      | some c =>
          ctx := c
          states := states + 1
          let ids := ctx.merge.items.map MergeItem.id
          if traverse ctx.merge.items true true (ids.length + 2) none != ids then bad := bad + 1
  IO.println s!"intermediate states checked: {states}, not tree-ordered: {bad}"
