import EgWalker.ReplaySchedule
import EgWalker.ReplaySteps

namespace EgWalker

/-!
# Reference-style insertion integration

The prepare version determines the insertion gap. The record list retains
concurrent and deleted insertions, so a new item may need to scan beyond that
gap. We use the same origin-left / conditional right-parent logic as the
unoptimized TypeScript reference's `apply1` and `integrate` functions.

In this initial model, IDs use natural-number replica identities rather than
string agent names. The tie-break compares `(replica, seq)` lexicographically;
validation must check that dataset agents are mapped consistently.
-/

/-- Find the internal record position of an insertion ID. -/
def recordIndexOfId (items : MergeItems) (id : EventId) : Option Nat :=
  (List.range items.length).find? (fun i =>
    match items[i]? with
    | some item => item.id == id
    | none => false)

/-- The prepare index denotes a *gap* after that many visible characters. -/
def prepareGapIndex (items : MergeItems) (index : Nat) : Option Nat :=
  let visibleCount := (items.filter visibleInPrepare).length
  if index > visibleCount then none
  else if index == 0 then some 0
  else (recordIndexAtPrepareIndex items (index - 1)).map (· + 1)

/-- A sentinel for the beginning of the CRDT list. Indices are shifted by 1. -/
def leftAnchorPosition (items : MergeItems) (origin : Option EventId) : Nat :=
  match origin with
  | none => 0
  | some id => ((recordIndexOfId items id).getD items.length) + 1

/-- The end sentinel compares after all allocated insertion records. -/
def rightAnchorPosition (items : MergeItems) (origin : Option EventId) : Nat :=
  match origin with
  | none => items.length
  | some id => (recordIndexOfId items id).getD items.length

/-- First inserted-or-deleted-in-prepare record at or after a gap. -/
def firstPresentAfter (items : MergeItems) (start : Nat) : Option MergeItem :=
  (items.drop start).find? (fun item => item.prepareCount > 0)

/-- The reference's conditional right parent for Fugue-style integration. -/
def insertionRightParent (items : MergeItems) (start : Nat)
    (left : Option EventId) : Option EventId :=
  match firstPresentAfter items start with
  | some item => if item.originLeft == left then some item.id else none
  | none => none

/--
Scan over prepare-invisible records, resolving concurrent insertions by their
stored left and right anchors. `fuel` decreases on every inspected record, so
Lean accepts the traversal as terminating even for arbitrary input records.
-/
def scanInsertionGap (items : MergeItems) (newItem : MergeItem)
    (start : Nat) : Nat :=
  let left := leftAnchorPosition items newItem.originLeft
  let right := rightAnchorPosition items newItem.rightParent
  let rec loop (fuel scanIndex destination : Nat) (scanning : Bool) : Nat :=
    match fuel with
    | 0 => destination
    | fuel + 1 =>
        match items[scanIndex]? with
        | none => destination
        | some other =>
          if other.prepareCount != 0 then destination
          else
            let otherLeft := leftAnchorPosition items other.originLeft
            if otherLeft < left then destination
            else
              let otherRight := rightAnchorPosition items other.rightParent
              if otherLeft == left && otherRight == right &&
                  eventIdLess newItem.id other.id then destination
              else
                let nextScanning :=
                  if otherLeft == left then otherRight < right else scanning
                let nextIndex := scanIndex + 1
                let nextDestination :=
                  if nextScanning then destination else nextIndex
                loop fuel nextIndex nextDestination nextScanning
  loop (items.length - start) start start false

/--
Integrate a newly authored insertion using the prepare gap and the recorded
origins of concurrent insertions. The item is immediately present in both
prepare and merged effect states; later retreat changes only prepare state.
-/
def applyNewInsertion (state : MergeState)
    (id : EventId) (index : Nat) (value : Char) : Option MergeState := do
  if (findMergeItem state.items id).isSome then
    none
  else
    let gap <- prepareGapIndex state.items index
    let left := (state.items[gap - 1]?).map MergeItem.id
    let left := if gap == 0 then none else left
    let right := insertionRightParent state.items gap left
    let item : MergeItem :=
      { id, value, prepareCount := 1, effectVisible := true,
        originLeft := left, rightParent := right }
    let destination := scanInsertionGap state.items item gap
    return { state with items := state.items.insertIdx destination item }

/-- Apply one new event after moving prepare state to its parent version. -/
def applyNewEvent (state : MergeState) (event : Event) : Option MergeState :=
  match event.op with
  | .insert index value => applyNewInsertion state event.id index value
  | .delete index => applyNewDeletion state event.id index

end EgWalker
