import EgWalker.ReplaySchedule
import EgWalker.ReplaySteps

namespace EgWalker

/-!
# Moving the prepare version

A newly applied operation changes both prepare and effect state. By contrast,
retreat and advance only change prepare state, preserving all merged effects.
The deletion target is resolved once on first application and stored by ID.
-/

/-- Retreat the prepare-state contribution of one previously applied event. -/
def retreatAppliedEvent (state : MergeState) (event : Event) : Option MergeState := do
  match event.op with
  | .insert _ _ =>
      let items <- retreatInsertion state.items event.id
      return { state with items := items }
  | .delete _ => retreatRecordedDeletion state event.id

/-- Advance the prepare-state contribution of one previously applied event. -/
def advanceAppliedEvent (state : MergeState) (event : Event) : Option MergeState := do
  match event.op with
  | .insert _ _ =>
      let items <- advanceInsertion state.items event.id
      return { state with items := items }
  | .delete _ => advanceRecordedDeletion state event.id

/--
Move prepare context from one causal version to another by retreating
operations in reverse causal order and advancing in causal order.

`applied` must contain every event in both versions in topological order.
`oldVersion` and `newVersion` must be causally closed. Those obligations are
not checked by this helper; they belong to the replay scheduler and are
established for every scheduled replay step by `WalkInvariant`
(`Proofs/WalkInvariant/ReplayWalkInvariant.lean`).
-/
def changePrepareVersion (state : MergeState) (applied : EventGraph)
    (oldVersion newVersion : List EventId) : Option MergeState := do
  let retreated <- (eventsToRetreat applied oldVersion newVersion).foldlM
    (fun current event => retreatAppliedEvent current event) state
  (eventsToAdvance applied oldVersion newVersion).foldlM
    (fun current event => advanceAppliedEvent current event) retreated

/--
Build a transition plan for the next event. Only already applied events may
be retreated or advanced, and the target comes from the event's parents.
-/
def prepareForEvent (state : MergeState) (fullGraph applied : EventGraph)
    (currentVersion : List EventId) (next : Event) : Option MergeState := do
  let targetVersion := parentVersionIds fullGraph next
  if targetVersion.all (fun id => applied.any (fun e => e.id == id)) then
    changePrepareVersion state applied currentVersion targetVersion
  else
    none

end EgWalker
