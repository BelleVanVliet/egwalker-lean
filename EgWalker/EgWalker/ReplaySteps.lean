import EgWalker.PrepareEffect

namespace EgWalker

/-!
# Executable deletion steps

Eg-walker must interpret a deletion index in its author's prepare version,
while updating the merged effect version. These definitions implement that
part of replay. Concurrent insertion placement and prepare-version scheduling
are defined in separate modules and composed by `ReplayEngine.lean`.
-/

/--
Merge records plus the stable insertion targets of deletions already applied.
We retain deletion targets because numeric indices may change when the
prepare version retreats or advances across concurrent histories.
-/
structure MergeState where
  items : MergeItems
  deletions : List RecordedDeletion
  deriving Repr

/-- An initially empty prepare/effect merge state. -/
def emptyMergeState : MergeState :=
  { items := [], deletions := [] }

/-- Look up the insertion targeted by a previously applied deletion event. -/
def recordedDeletionTarget (state : MergeState)
    (deletionId : EventId) : Option EventId :=
  (state.deletions.find? (fun d => d.deletionId == deletionId)).map
    RecordedDeletion.targetId

/--
Apply a *new* deletion. Its index is resolved in the current prepare version,
not in the merged effect version. The same insertion can be concurrently
removed more than once: effect visibility remains false after the first
removal, while prepare deletion counts track temporary causal context.

Reject missing targets, repeated deletion event IDs, or a target not currently
visible in the prepare version. This function must only be called after the
replay engine has adjusted the prepare version to the event's causal parents.
-/
def applyNewDeletion (state : MergeState)
    (deletionId : EventId) (index : Nat) : Option MergeState := do
  if (recordedDeletionTarget state deletionId).isSome then
    none
  else
    let deletion <- resolveDeletion state.items deletionId index
    let item <- findMergeItem state.items deletion.targetId
    if item.prepareCount == 1 then
      let items <- replaceMergeItem state.items
        { item with prepareCount := item.prepareCount + 1,
                    effectVisible := false }
      some { items := items, deletions := deletion :: state.deletions }
    else
      none

/--
Temporarily undo the prepare-version part of a previously applied deletion.
The merged effect version is deliberately unchanged: retreat is not undo.
-/
def retreatRecordedDeletion (state : MergeState)
    (deletionId : EventId) : Option MergeState := do
  let target <- recordedDeletionTarget state deletionId
  let items <- retreatDeletion state.items target
  some { state with items := items }

/--
Restore the prepare-version part of a previously applied deletion.
It does not apply the deletion to the effect version again.
-/
def advanceRecordedDeletion (state : MergeState)
    (deletionId : EventId) : Option MergeState := do
  let target <- recordedDeletionTarget state deletionId
  let items <- advanceDeletion state.items target
  some { state with items := items }

/--
Illustration: the concurrent 'X' appears in the effect version but not
in Alice's prepare version. Alice's deletion of index zero removes 'A'.
-/
def exampleDeletionState : MergeState :=
  { items := concurrentIndexExample, deletions := [] }

def exampleAfterDeletion : Option MergeState :=
  applyNewDeletion exampleDeletionState { replica := 1, seq := 2 } 0

#eval exampleAfterDeletion.map (fun state => prepareText state.items)
#eval exampleAfterDeletion.map (fun state => effectText state.items)
#eval exampleAfterDeletion.map (fun state => state.deletions)
#eval (exampleAfterDeletion.bind
  (fun state => retreatRecordedDeletion state { replica := 1, seq := 2 })).map
  (fun state => (prepareText state.items, effectText state.items))
#eval (exampleAfterDeletion.bind
  (fun state => retreatRecordedDeletion state { replica := 1, seq := 2 })).bind
  (fun state =>
    (advanceRecordedDeletion state { replica := 1, seq := 2 }).map
      (fun restored => (prepareText restored.items, effectText restored.items)))

end EgWalker
