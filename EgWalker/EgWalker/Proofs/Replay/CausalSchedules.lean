import EgWalker.Proofs.Basic.ListLemmas
import EgWalker.Proofs.Replay.VersionsAndCounts

/-!
# CausalSchedules

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section AZ: Exact scheduler membership changes
-- ============================================================

/--
For an already-applied event, retreat selects that event
exactly when it belongs to the old version but not the
new version.
-/
theorem retreat_schedule_exact_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (happlied : event ∈ applied) :
    event ∈ eventsToRetreat applied oldVersion newVersion ↔
      oldVersion.contains event.id = true ∧
      newVersion.contains event.id = false := by
  cases hOld : oldVersion.contains event.id <;>
    cases hNew : newVersion.contains event.id <;>
    simp [eventsToRetreat_membership,
      happlied, hOld, hNew]

/--
For an already-applied event, advance selects that event
exactly when it belongs to the new version but not the
old version.
-/
theorem advance_schedule_exact_membership
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (happlied : event ∈ applied) :
    event ∈ eventsToAdvance applied oldVersion newVersion ↔
      oldVersion.contains event.id = false ∧
      newVersion.contains event.id = true := by
  cases hOld : oldVersion.contains event.id <;>
    cases hNew : newVersion.contains event.id <;>
    simp [eventsToAdvance_membership,
      happlied, hOld, hNew]

/--
An already-applied event is scheduled for retreat or
advance exactly when its membership changes between
the old and new prepare versions.

This characterizes the complete set of events selected
for a prepare-version transition.
-/
theorem transition_schedule_exact_changes
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (happlied : event ∈ applied) :
    (event ∈ eventsToRetreat
        applied oldVersion newVersion ∨
     event ∈ eventsToAdvance
        applied oldVersion newVersion) ↔
      oldVersion.contains event.id ≠
        newVersion.contains event.id := by
  cases hOld : oldVersion.contains event.id <;>
    cases hNew : newVersion.contains event.id <;>
    simp [retreat_schedule_exact_membership,
      advance_schedule_exact_membership,
      happlied, hOld, hNew]

/--
If an already-applied event has the same membership
in both causal versions, it is selected for neither
retreat nor advance.

Unchanged causal contributions require no transition.
-/
theorem unchanged_event_not_scheduled
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (happlied : event ∈ applied)
    (hunchanged :
      oldVersion.contains event.id =
        newVersion.contains event.id) :
    event ∉ eventsToRetreat
      applied oldVersion newVersion ∧
    event ∉ eventsToAdvance
      applied oldVersion newVersion := by
  have hnot :
      ¬(event ∈ eventsToRetreat
          applied oldVersion newVersion ∨
        event ∈ eventsToAdvance
          applied oldVersion newVersion) := by
    intro hscheduled
    have hdifferent :=
      (transition_schedule_exact_changes
        applied oldVersion newVersion
        event happlied).mp hscheduled
    exact hdifferent hunchanged

  constructor
  · intro hretreat
    exact hnot (Or.inl hretreat)
  · intro hadvance
    exact hnot (Or.inr hadvance)


-- ============================================================
-- Section BA: Filtering preserves sequence order
-- ============================================================


-- ============================================================
-- Section BB: Advance schedule preserves input order
-- ============================================================

/--
The advance schedule is a sublist of the applied
event sequence.

Consequently, advancing cannot reorder the events
that it selects from the input history.

If the applied history is topologically ordered,
the selected advance events retain that relative order.
-/
theorem advance_schedule_sublist
    (applied : EventGraph)
    (oldVersion newVersion : List EventId) :
    (eventsToAdvance applied
      oldVersion newVersion).Sublist applied := by
  unfold eventsToAdvance
  exact filter_preserves_sublist applied
    (fun event =>
      newVersion.contains event.id &&
      !(oldVersion.contains event.id))


-- ============================================================
-- Section BC: Retreat schedule reverses input order
-- ============================================================

/--
Reversing the retreat schedule gives a sublist of
the applied event sequence.

Thus, retreat processes its selected events in the
opposite order from their occurrence in the input.

For a topologically ordered applied history, this
provides the necessary reverse traversal order.
-/
theorem retreat_schedule_reverse_sublist
    (applied : EventGraph)
    (oldVersion newVersion : List EventId) :
    ((eventsToRetreat applied
      oldVersion newVersion).reverse).Sublist applied := by
  unfold eventsToRetreat
  simp only [List.reverse_reverse]
  exact filter_preserves_sublist applied
    (fun event =>
      oldVersion.contains event.id &&
      !(newVersion.contains event.id))


-- ============================================================
-- Section BD: Scheduled events were previously applied
-- ============================================================

/--
Every event selected for retreat belongs to the
previously applied event history.

The transition scheduler never invents events.
-/
theorem retreat_schedule_event_applied
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hretreat :
      event ∈ eventsToRetreat
        applied oldVersion newVersion) :
    event ∈ applied := by
  exact
    (eventsToRetreat_membership
      applied oldVersion newVersion event).mp
        hretreat |>.1

/--
Every event selected for advance belongs to the
previously applied event history.
-/
theorem advance_schedule_event_applied
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (hadvance :
      event ∈ eventsToAdvance
        applied oldVersion newVersion) :
    event ∈ applied := by
  exact
    (eventsToAdvance_membership
      applied oldVersion newVersion event).mp
        hadvance |>.1


-- ============================================================
-- Section BE: Equivalent versions need no transitions
-- ============================================================

/--
If two versions contain exactly the same event IDs,
no event needs to be retreated.

This generalizes the same-version theorem from AY:
the two lists need not have the same order.
-/
theorem retreat_schedule_equivalent_versions
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hsame :
      SameVersionMembers oldVersion newVersion) :
    eventsToRetreat applied
      oldVersion newVersion = [] := by
  have hfalse : ∀ event : Event,
      (oldVersion.contains event.id &&
        !(newVersion.contains event.id)) = false := by
    intro event
    rw [hsame event.id]
    cases h : newVersion.contains event.id <;>
      simp

  unfold eventsToRetreat
  have hfilter :
      applied.filter (fun event =>
        oldVersion.contains event.id &&
        !(newVersion.contains event.id)) = [] := by
    induction applied with
    | nil =>
        rfl
    | cons event rest ih =>
        simp [hfalse event, ih]
  rw [hfilter]
  rfl

/--
Equivalent causal versions also require no advances.
-/
theorem advance_schedule_equivalent_versions
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hsame :
      SameVersionMembers oldVersion newVersion) :
    eventsToAdvance applied
      oldVersion newVersion = [] := by
  have hfalse : ∀ event : Event,
      (newVersion.contains event.id &&
        !(oldVersion.contains event.id)) = false := by
    intro event
    rw [hsame event.id]
    cases h : newVersion.contains event.id <;>
      simp

  unfold eventsToAdvance
  induction applied with
  | nil =>
      rfl
  | cons event rest ih =>
      simp [hfalse event, ih]

/--
Changing between extensionally equivalent causal versions
leaves the complete merge state unchanged.

The order of IDs inside the version lists is irrelevant.
-/
theorem changePrepareVersion_equivalent_versions
    (state : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (hsame :
      SameVersionMembers oldVersion newVersion) :
    changePrepareVersion state applied
      oldVersion newVersion = some state := by
  simp [changePrepareVersion,
    retreat_schedule_equivalent_versions
      applied oldVersion newVersion hsame,
    advance_schedule_equivalent_versions
      applied oldVersion newVersion hsame]


-- ============================================================
-- Section BF: Retreat and advance cannot overlap
-- ============================================================

/--
An event cannot occur in both transition schedules.

This follows directly from the opposing membership
conditions: retreat removes old-only events, while
advance introduces new-only events.
-/
theorem transition_schedules_disjoint
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    ¬(event ∈ eventsToRetreat
        applied oldVersion newVersion ∧
      event ∈ eventsToAdvance
        applied oldVersion newVersion) := by
  intro hboth
  exact retreat_advance_disjoint
    applied oldVersion newVersion event
    hboth.1 hboth.2

end EgWalker
