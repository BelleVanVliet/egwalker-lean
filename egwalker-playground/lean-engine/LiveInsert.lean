import EgWalker.InsertionIntegration

/-!
# Array-indexed insertion integration (playground adapter)

The verified `applyNewInsertion` reads merge records with `items[i]?` on a
`List` inside loops over `i`: `recordIndexOfId` (used for every anchor
position), `recordIndexAtPrepareIndex` and the scan of `scanInsertionGap`.
Each such loop costs O(n²) on n records.

Here each of those functions is written once over an abstract record lookup
`get : Nat → Option MergeItem` (`recIdx`, `recAtPrep`, `scanLoop`, …). With
`get i := items[i]?` it is definitionally the verified function
(`recordIndexOfId_eq`, `scanInsertionGap_eq`, …); with `get i := arr[i]?` for
`arr := items.toArray` every access is O(1). The two lookups agree
(`List.getElem?_toArray`), so `applyNewInsertionFast = applyNewInsertion` and
`applyNewEventFast = applyNewEvent` (**equal functions**, theorems below).
-/

namespace EgWalker

def recIdx (get : Nat → Option MergeItem) (len : Nat) (id : EventId) : Option Nat :=
  (List.range len).find? (fun i =>
    match get i with
    | some item => item.id == id
    | none => false)

def leftA (get : Nat → Option MergeItem) (len : Nat) (origin : Option EventId) : Nat :=
  match origin with
  | none => 0
  | some id => ((recIdx get len id).getD len) + 1

def rightA (get : Nat → Option MergeItem) (len : Nat) (origin : Option EventId) : Nat :=
  match origin with
  | none => len
  | some id => (recIdx get len id).getD len

def recAtPrep (get : Nat → Option MergeItem) (len : Nat) (index : Nat) : Option Nat :=
  ((List.range len).filter
    (fun i => match get i with
      | some item => visibleInPrepare item
      | none => false))[index]?

def prepGap (items : MergeItems) (get : Nat → Option MergeItem) (index : Nat) : Option Nat :=
  let visibleCount := (items.filter visibleInPrepare).length
  if index > visibleCount then none
  else if index == 0 then some 0
  else (recAtPrep get items.length (index - 1)).map (· + 1)

def scanLoop (get : Nat → Option MergeItem) (len : Nat) (newItem : MergeItem) (left right : Nat) :
    Nat → Nat → Nat → Bool → Nat
  | 0, _, destination, _ => destination
  | fuel + 1, scanIndex, destination, scanning =>
      match get scanIndex with
      | none => destination
      | some other =>
        if other.prepareCount != 0 then destination
        else
          let otherLeft := leftA get len other.originLeft
          if otherLeft < left then destination
          else
            let otherRight := rightA get len other.rightParent
            if otherLeft == left && otherRight == right &&
                eventIdLess newItem.id other.id then destination
            else
              let nextScanning :=
                if otherLeft == left then otherRight < right else scanning
              let nextIndex := scanIndex + 1
              let nextDestination :=
                if nextScanning then destination else nextIndex
              scanLoop get len newItem left right fuel nextIndex nextDestination nextScanning

def scanGap (get : Nat → Option MergeItem) (len : Nat) (newItem : MergeItem) (start : Nat) : Nat :=
  let left := leftA get len newItem.originLeft
  let right := rightA get len newItem.rightParent
  scanLoop get len newItem left right (len - start) start start false

/-- `applyNewInsertion` with O(1) record access (one `toArray` per insertion). -/
def applyNewInsertionFast (state : MergeState)
    (id : EventId) (index : Nat) (value : Char) : Option MergeState := do
  if (findMergeItem state.items id).isSome then
    none
  else
    let arr := state.items.toArray
    let get := fun i => arr[i]?
    let gap <- prepGap state.items get index
    let left := (state.items[gap - 1]?).map MergeItem.id
    let left := if gap == 0 then none else left
    let right := insertionRightParent state.items gap left
    let item : MergeItem :=
      { id, value, prepareCount := 1, effectVisible := true,
        originLeft := left, rightParent := right }
    let destination := scanGap get arr.size item gap
    return { state with items := state.items.insertIdx destination item }

def applyNewEventFast (state : MergeState) (event : Event) : Option MergeState :=
  match event.op with
  | .insert index value => applyNewInsertionFast state event.id index value
  | .delete index => applyNewDeletion state event.id index

/-! ## The list instances are the verified definitions -/

theorem recordIndexOfId_eq (items : MergeItems) (id : EventId) :
    recordIndexOfId items id = recIdx (fun i => items[i]?) items.length id := rfl

theorem leftAnchorPosition_eq (items : MergeItems) (o : Option EventId) :
    leftAnchorPosition items o = leftA (fun i => items[i]?) items.length o := by
  cases o <;> rfl

theorem rightAnchorPosition_eq (items : MergeItems) (o : Option EventId) :
    rightAnchorPosition items o = rightA (fun i => items[i]?) items.length o := by
  cases o <;> rfl

theorem prepareGapIndex_eq (items : MergeItems) (index : Nat) :
    prepareGapIndex items index = prepGap items (fun i => items[i]?) index := rfl

theorem scanLoop_eq (items : MergeItems) (newItem : MergeItem) (left right : Nat) :
    ∀ (fuel scanIndex destination : Nat) (scanning : Bool),
      scanInsertionGap.loop items newItem left right fuel scanIndex destination scanning =
        scanLoop (fun i => items[i]?) items.length newItem left right fuel scanIndex destination scanning
  | 0, _, _, _ => by simp [scanInsertionGap.loop, scanLoop]
  | fuel + 1, scanIndex, destination, scanning => by
      simp only [scanInsertionGap.loop, scanLoop, leftAnchorPosition_eq, rightAnchorPosition_eq,
        scanLoop_eq items newItem left right fuel]
      rfl

theorem scanInsertionGap_eq (items : MergeItems) (newItem : MergeItem) (start : Nat) :
    scanInsertionGap items newItem start = scanGap (fun i => items[i]?) items.length newItem start := by
  simp only [scanInsertionGap, scanGap, leftAnchorPosition_eq, rightAnchorPosition_eq, scanLoop_eq]

/-! ## Array lookups agree with list lookups -/

theorem toArray_get (items : MergeItems) :
    (fun (i : Nat) => items.toArray[i]?) = (fun (i : Nat) => items[i]?) := by
  funext i; exact List.getElem?_toArray

/-- **The array-indexed insertion is the verified insertion.** -/
theorem applyNewInsertionFast_eq (state : MergeState) (id : EventId) (index : Nat) (value : Char) :
    applyNewInsertionFast state id index value = applyNewInsertion state id index value := by
  unfold applyNewInsertionFast applyNewInsertion
  simp only [toArray_get, List.size_toArray, prepareGapIndex_eq, scanInsertionGap_eq]

/-- **The array-indexed event application is the verified one.** -/
theorem applyNewEventFast_eq (state : MergeState) (event : Event) :
    applyNewEventFast state event = applyNewEvent state event := by
  unfold applyNewEventFast applyNewEvent
  cases event.op <;> simp only [applyNewInsertionFast_eq]

end EgWalker
