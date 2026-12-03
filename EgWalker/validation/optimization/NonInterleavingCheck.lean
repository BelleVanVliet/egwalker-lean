import EgWalker

/-!
# Randomized check of non-interleaving (TESTING, not proof)

A base document is typed sequentially. Then two replicas concurrently type a
*passage* each: a chain of insertions, each with the previous one as its only
parent. Each step is *forward* (insert right after the previous character) or
*backward* (insert at the previous character's index, i.e. before it). A third
replica concurrently makes random insertions and deletions.

Checked properties of the final record order (global element order):

* (NI) the two passages are not interleaved: restricted to their characters,
  the order is `P ++ Q` or `Q ++ P` (each internally in document order);
* (NIv) the same in the visible document, after the third replica's deletions;
* (C) a naive "contiguity" property, where nothing else lies between the characters of one
  passage. It is EXPECTED to fail; it is counted, not asserted.

Run: `lake env lean --run validation/optimization/NonInterleavingCheck.lean [trials]`.
-/

open EgWalker

structure Rng where
  s : Nat

def Rng.next (r : Rng) (bound : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (if bound == 0 then 0 else (s / 65536) % bound, ⟨s⟩)

def eid (r s : Nat) : EventId := { replica := r, seq := s }

/-- A passage by replica `rep` starting at index `start`, with parent `p0`.
    `dirs[k] = true` means forward. Returns events. -/
def passage (rep : Nat) (p0 : EventId) (start : Nat) (dirs : List Bool) (chars : List Char) :
    EventGraph := Id.run do
  let mut evs : EventGraph := []
  let mut parent := p0
  let mut idx := start
  let mut k := 0
  for c in chars do
    let fwd := (dirs[k]?).getD true
    let i := if k == 0 then start else if fwd then idx + 1 else idx
    let id := eid rep k
    evs := evs ++ [{ id, parents := [parent], op := .insert i c }]
    parent := id
    idx := i
    k := k + 1
  return evs

def restrictIds (order : List EventId) (s : List EventId) : List EventId :=
  order.filter (fun x => s.contains x)

def notInterleaved (order P Q : List EventId) : Bool :=
  let r := restrictIds order (P ++ Q)
  let rp := restrictIds order P
  let rq := restrictIds order Q
  r == rp ++ rq || r == rq ++ rp

def contiguous (order P : List EventId) : Bool :=
  let pos := P.filterMap (fun x => order.idxOf? x)
  match pos.min?, pos.max? with
  | some a, some b => b + 1 - a == P.length
  | _, _ => true

/-- Is the passage a tree chain in the final record list (each character's
    tree parent is its predecessor)? This is the hypothesis of the Lean theorem
    `concurrent_passages_nonInterleaved`. -/
def isTreeChain (items : MergeItems) (P : List EventId) : Bool :=
  let par (y : EventId) : Option EventId :=
    match items.find? (·.id == y) with
    | some it => (match it.rightParent with | some r => some r | none => it.originLeft)
    | none => none
  (P.zip P.tail).all (fun (x, y) => par y == some x)

def main (args : List String) : IO UInt32 := do
  let trials := (args[0]? >>= String.toNat?).getD 500
  let mut r : Rng := ⟨20261129⟩
  let mut failNI := 0
  let mut failNIv := 0
  let mut nonContig := 0
  let mut notChain := 0
  let mut ran := 0
  for _ in [0:trials] do
    let (baseLen, r1) := r.next 5; r := r1
    let base : EventGraph := (List.range (baseLen + 1)).map (fun k =>
      { id := eid 0 k, parents := if k == 0 then [] else [eid 0 (k - 1)],
        op := .insert k (Char.ofNat (65 + k)) })
    let top := eid 0 baseLen
    let docLen := baseLen + 1
    let (s1, r2) := r.next (docLen + 1); r := r2
    let (s2', r3) := r.next 2; r := r3
    let s2 := if s2' == 0 then s1 else (s1 + 1) % (docLen + 1)
    let (m1, r4) := r.next 4; r := r4
    let (m2, r5) := r.next 4; r := r5
    let mut d1 : List Bool := []
    let mut d2 : List Bool := []
    for _ in [0:m1 + 1] do
      let (b, rr) := r.next 2; r := rr; d1 := d1 ++ [b == 0]
    for _ in [0:m2 + 1] do
      let (b, rr) := r.next 2; r := rr; d2 := d2 ++ [b == 0]
    let P := passage 1 top s1 d1 ((List.range (m1 + 1)).map (fun k => Char.ofNat (97 + k)))
    let Q := passage 2 top s2 d2 ((List.range (m2 + 1)).map (fun k => Char.ofNat (110 + k)))
    -- a third, concurrent replica: one random insertion and one random deletion
    let (i3, r6) := r.next (docLen + 1); r := r6
    let (j3, r7) := r.next docLen; r := r7
    let T : EventGraph :=
      [ { id := eid 3 0, parents := [top], op := .insert i3 'z' },
        { id := eid 3 1, parents := [eid 3 0], op := .delete j3 } ]
    -- a later event that has seen everything and inserts at a random index
    let heads := [(P.getLast?.map Event.id).getD top, (Q.getLast?.map Event.id).getD top, eid 3 1]
    let (i4, r8) := r.next (docLen + m1 + m2 + 2); r := r8
    let M : EventGraph := [{ id := eid 4 0, parents := heads, op := .insert i4 '#' }]
    let g := base ++ P ++ Q ++ T ++ M
    match replayEgWalkerState g with
    | none => pure ()
    | some s =>
        ran := ran + 1
        let order := s.items.map MergeItem.id
        let visible := (s.items.filter (·.effectVisible)).map MergeItem.id
        let pIds := P.map Event.id
        let qIds := Q.map Event.id
        if !notInterleaved order pIds qIds then
          failNI := failNI + 1
          if failNI ≤ 2 then IO.println s!"NI FAIL {reprStr g}"
        if !notInterleaved visible pIds qIds then
          failNIv := failNIv + 1
        if !(isTreeChain s.items pIds && isTreeChain s.items qIds) then
          notChain := notChain + 1
        if !(contiguous order pIds && contiguous order qIds) then
          nonContig := nonContig + 1
  IO.println s!"ran {ran}: interleaving failures (global) {failNI}, (visible) {failNIv}; passages that are not tree chains {notChain}; non-contiguous passages {nonContig} (expected > 0)"
  return if failNI + failNIv + notChain == 0 then 0 else 1
