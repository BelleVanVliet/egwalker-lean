import EgWalker.EventGraph

namespace EgWalker

/--
One inserted character in Eg-walker's temporary merge state.

The character identity never changes. `prepareCount = 0` means the insertion
is not yet in the prepare version, `1` means visible in that version, and
`2 + n` means that the insertion has been deleted `n + 1` times in the prepare
version. Multiple deletion counts matter when concurrent deletes target the
same insertion. `effectVisible` tracks the merged effect version separately.

The paper's internal records can omit `value`; we keep it to make this
executable teaching model produce actual text later.
-/
structure MergeItem where
  id : EventId
  value : Char
  prepareCount : Nat
  effectVisible : Bool
  originLeft : Option EventId := none
  rightParent : Option EventId := none
  deriving Repr, DecidableEq

/-- The currently allocated character records, including tombstones. -/
abbrev MergeItems := List MergeItem

/-- A character is visible in the prepare version exactly at state 1. -/
def visibleInPrepare (item : MergeItem) : Bool :=
  item.prepareCount == 1

/-- A character is visible in the effect version when not deleted there. -/
def visibleInEffect (item : MergeItem) : Bool :=
  item.effectVisible

/-- The prepare-version character sequence (only currently visible items). -/
def prepareText (items : MergeItems) : List Char :=
  (items.filter visibleInPrepare).map MergeItem.value

/-- The effect-version character sequence (only currently visible items). -/
def effectText (items : MergeItems) : List Char :=
  (items.filter visibleInEffect).map MergeItem.value

/-- Find a character record by the insertion event that created it. -/
def findMergeItem (items : MergeItems) (id : EventId) : Option MergeItem :=
  items.find? (fun item => item.id == id)

/--
Replace an existing insertion record. Reject missing IDs rather than silently
accepting an update that did nothing. Unique insertion IDs are assumed.
-/
def replaceMergeItem (items : MergeItems) (newItem : MergeItem) : Option MergeItems :=
  if items.any (fun item => item.id == newItem.id) then
    some (items.map (fun item => if item.id == newItem.id then newItem else item))
  else
    none

/--
Retreat an insertion in the prepare version. Its effect-version state stays
unchanged: retreat changes context, not the already-merged document.
-/
def retreatInsertion (items : MergeItems) (id : EventId) : Option MergeItems := do
  let item <- findMergeItem items id
  if item.prepareCount == 1 then
    replaceMergeItem items { item with prepareCount := 0 }
  else
    none

/--
Advance an already-allocated insertion back into the prepare version.
Advancing does not apply that insertion to the effect version a second time.
-/
def advanceInsertion (items : MergeItems) (id : EventId) : Option MergeItems := do
  let item <- findMergeItem items id
  if item.prepareCount == 0 then
    replaceMergeItem items { item with prepareCount := 1 }
  else
    none

/--
Advance a deletion targeting a particular insertion. Only an insertion that
is currently visible in the prepare version can be targeted by a NEW deletion;
undoing and redoing an already recorded deletion may act on count >= 1.
-/
def advanceDeletion (items : MergeItems) (target : EventId) : Option MergeItems := do
  let item <- findMergeItem items target
  if item.prepareCount > 0 then
    replaceMergeItem items { item with prepareCount := item.prepareCount + 1 }
  else
    none

/-- Retreat a recorded deletion, restoring one prepare-version deletion count. -/
def retreatDeletion (items : MergeItems) (target : EventId) : Option MergeItems := do
  let item <- findMergeItem items target
  if item.prepareCount >= 2 then
    replaceMergeItem items { item with prepareCount := item.prepareCount - 1 }
  else
    none

/--
A basic sample: after one insertion the prepare and effect versions contain 'A'.
Retreating the insertion empties only the prepare version.
-/
def sampleItem : MergeItem :=
  { id := { replica := 1, seq := 1 }, value := 'A',
    prepareCount := 1, effectVisible := true }

#eval (retreatInsertion [sampleItem] sampleItem.id).map prepareText
#eval (retreatInsertion [sampleItem] sampleItem.id).map effectText
#eval ((retreatInsertion [sampleItem] sampleItem.id).bind
  (fun items => advanceInsertion items sampleItem.id)).map prepareText

end EgWalker

namespace EgWalker

/--
Return the insertion identities and characters currently visible in the
prepare version. The order of records is their internal sequence order.
This is an executable view used for interpreting an event's original index.
-/
def prepareTaggedDocument (items : MergeItems) : List (EventId × Char) :=
  (items.filter visibleInPrepare).map (fun item => (item.id, item.value))

/--
Return the insertion identities and characters visible in the merged effect
version. Keeping insertion IDs lets the correctness specification distinguish
equal character values inserted by different events.
-/
def effectTaggedDocument (items : MergeItems) : List (EventId × Char) :=
  (items.filter visibleInEffect).map (fun item => (item.id, item.value))

/--
Resolve a deletion position in the author's prepare version to the identity
of the insertion it targets. Invalid positions return `none`.
The position is NOT interpreted in the effect version.
-/
def insertionAtPrepareIndex (items : MergeItems) (index : Nat) : Option EventId :=
  ((items.filter visibleInPrepare)[index]?).map MergeItem.id

/--
Return the internal record index of the insertion at a prepare-version
position. This is useful for insertion placement when prepare and effect
visibility differ, but does not itself implement Eg-walker's tie-breaking.
-/
def recordIndexAtPrepareIndex (items : MergeItems) (index : Nat) : Option Nat :=
  ((List.range items.length).filter
    (fun i => match items[i]? with
      | some item => visibleInPrepare item
      | none => false))[index]?

/--
A deletion needs a stable insertion target to be replayed or retreated after
concurrent edits shift document indices. The deletion event itself retains
its own ID; its target is the ID of an earlier insertion event.
-/
structure RecordedDeletion where
  deletionId : EventId
  targetId : EventId
  deriving Repr, DecidableEq

/--
Resolve and record a new deletion against its author's prepare version.
This intentionally does not mutate the prepare or effect state: resolving
which character the author meant is separate from applying the deletion.
-/
def resolveDeletion (items : MergeItems) (deletionId : EventId)
    (index : Nat) : Option RecordedDeletion := do
  let targetId <- insertionAtPrepareIndex items index
  return { deletionId, targetId }

/--
A small concurrency test: `X` is visible in the effect version but absent
from the prepare version, so prepare index 0 still targets the `A` insertion.
-/
def concurrentIndexExample : MergeItems :=
  [ { id := { replica := 2, seq := 1 }, value := 'X',
      prepareCount := 0, effectVisible := true },
    { id := { replica := 1, seq := 1 }, value := 'A',
      prepareCount := 1, effectVisible := true } ]

#eval prepareText concurrentIndexExample
#eval effectText concurrentIndexExample
#eval insertionAtPrepareIndex concurrentIndexExample 0
#eval resolveDeletion concurrentIndexExample { replica := 1, seq := 2 } 0
#eval insertionAtPrepareIndex concurrentIndexExample 1

end EgWalker
