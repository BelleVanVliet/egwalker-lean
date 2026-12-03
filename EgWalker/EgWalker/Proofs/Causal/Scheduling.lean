import EgWalker.Proofs.Causal.SchedulerValidity
import EgWalker.ReplayEngine

/-!
# Schedule coverage and causal ordering

`Causal/SchedulerValidity.lean` proves that every structurally valid graph
has a successful topological schedule (`topologicalEvents_succeeds_of_structurallyValid`).

This module establishes stronger properties of that schedule:

1. The scheduler covers exactly the source event IDs.
2. The resulting order respects the actual readiness checks.
3. Every scheduled event has its direct parents in its prefix.
4. Structural validity rules out scheduling failure during replay.

These theorems do not assume successful edit replay.

The scheduler development is split into: `Causal/ReplayWitness` (successful
replay steps), `Causal/SchedulerSoundness` (what a successful schedule looks
like), `Causal/SchedulerProgress` (failure means a blocked prefix),
`Causal/SchedulerValidity` (structural validity rules that out) and this module.
-/

namespace EgWalker

-- ============================================================
-- SV1. Every scheduled ID originates from the input graph
-- ============================================================

private theorem scheduled_ids_subset_graph
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    ∀ id, id ∈ schedule.map Event.id →
      id ∈ graph.map Event.id := by
  intro id hmember

  obtain ⟨event, hevent, hid⟩ :=
    List.mem_map.mp hmember

  exact List.mem_map.mpr
    ⟨event,
      topologicalEvents_only_input_events
        graph schedule event hschedule hevent,
      hid⟩

/--
Every event ID in a successful scheduler output occurs
in the input graph, and every input event ID occurs in
the scheduler output.

This is stronger than knowing the output has the correct
length and contains only input events.
-/
theorem topologicalEvents_exact_ids
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    ∀ id,
      id ∈ schedule.map Event.id ↔
      id ∈ graph.map Event.id := by
  intro id
  constructor

  · exact scheduled_ids_subset_graph
      graph schedule hschedule id

  · intro hgraph

    by_cases hscheduled : id ∈ schedule.map Event.id
    · exact hscheduled

    · have hnodup :
          (id :: schedule.map Event.id).Nodup :=
        (List.nodup_cons).mpr
          ⟨hscheduled,
            topologicalEvents_unique_ids
              graph schedule hschedule⟩

      have hsubset :
          (id :: schedule.map Event.id) ⊆
            graph.map Event.id := by
        intro other hmember

        rcases List.mem_cons.mp hmember with
          hfirst | hrest

        · subst other
          exact hgraph

        · exact scheduled_ids_subset_graph
            graph schedule hschedule other hrest

      have hlength :=
        List.Nodup.length_le_of_subset
          hnodup hsubset

      have hsameLength :=
        topologicalEvents_length
          graph schedule hschedule

      simp only
        [List.length_cons, List.length_map] at hlength

      omega

/--
Every event in the source graph has a corresponding
scheduled occurrence with the same event ID.
-/
theorem topologicalEvents_covers_event_id
    (graph schedule : EventGraph)
    (event : Event)
    (hschedule : topologicalEvents graph = some schedule)
    (hevent : event ∈ graph) :
    ∃ selected,
      selected ∈ schedule ∧
      selected.id = event.id := by

  have hgraph :
      event.id ∈ graph.map Event.id :=
    List.mem_map.mpr ⟨event, hevent, rfl⟩

  have hscheduled :
      event.id ∈ schedule.map Event.id :=
    (topologicalEvents_exact_ids
      graph schedule hschedule event.id).mpr hgraph

  exact List.mem_map.mp hscheduled


-- ============================================================
-- SV2. Reversing the visited list preserves readiness
-- ============================================================

/--
The readiness test only depends on which event IDs have
been visited, not on their list order.

Reversing the visited events therefore preserves each
Boolean ID membership test.
-/
private theorem schedule_any_reverse
    (events : EventGraph) (id : EventId) :
    (events.reverse.any
      (fun event => event.id == id)) =
    events.any
      (fun event => event.id == id) := by

  have hforward :
      events.any (fun event => event.id == id) = true →
      events.reverse.any
        (fun event => event.id == id) = true := by
    intro h

    obtain ⟨event, hmem, hmatch⟩ :=
      (List.any_eq_true).mp h

    have hreverse :
        event ∈ events.reverse := by
      simpa using hmem

    exact (List.any_eq_true).mpr
      ⟨event, hreverse, hmatch⟩

  have hbackward :
      events.reverse.any
        (fun event => event.id == id) = true →
      events.any (fun event => event.id == id) = true := by
    intro h

    obtain ⟨event, hmem, hmatch⟩ :=
      (List.any_eq_true).mp h

    have horiginal :
        event ∈ events := by
      simpa using hmem

    exact (List.any_eq_true).mpr
      ⟨event, horiginal, hmatch⟩

  cases hleft :
      events.reverse.any
        (fun event => event.id == id) with

  | false =>
      cases hright :
          events.any (fun event => event.id == id) with

      | false =>
          rfl

      | true =>
          have hcontr := hforward hright
          rw [hleft] at hcontr
          cases hcontr

  | true =>
      cases hright :
          events.any (fun event => event.id == id) with

      | false =>
          have hcontr := hbackward hleft
          rw [hright] at hcontr
          cases hcontr

      | true =>
          rfl

/--
An event is ready after a collection of events if and
only if it is ready after the reversed collection.
-/
theorem readyAfter_reverse
    (done : EventGraph) (event : Event) :
    readyAfter done.reverse event =
      readyAfter done event := by
  simp only [readyAfter, schedule_any_reverse]


-- ============================================================
-- SV3. Forward-order scheduling certificate
-- ============================================================

/--
A certificate that each scheduled event passed the
readiness check against exactly the events preceding it.

This represents the schedule in forward execution order.
-/
def DirectReadyAlong : EventGraph → EventGraph → Prop
  | _, [] => True
  | done, event :: rest =>
      readyAfter done event = true ∧
      DirectReadyAlong (done ++ [event]) rest

/--
If a sequence has already been certified, a further
ready event can be appended while preserving the
certificate.
-/
private theorem directReadyAlong_append_one
    (base events : EventGraph) (event : Event) :
    DirectReadyAlong base events →
    readyAfter (base ++ events) event = true →
    DirectReadyAlong base (events ++ [event]) := by

  induction events generalizing base with

  | nil =>
      intro _ hlast

      change readyAfter base event = true ∧ True
      exact ⟨by simpa using hlast, trivial⟩

  | cons first rest ih =>
      intro htrace hlast

      change
        readyAfter base first = true ∧
        DirectReadyAlong
          (base ++ [first]) rest at htrace

      change
        readyAfter base first = true ∧
        DirectReadyAlong
          (base ++ [first]) (rest ++ [event])

      refine ⟨htrace.1, ?_⟩

      exact ih (base ++ [first]) htrace.2
        (by simpa [List.append_assoc] using hlast)

/--
Convert the existing reverse-order scheduler certificate
into a forward-order certificate.

The scheduler's accumulator stores events in reverse.
The actual returned schedule reverses that accumulator.
-/
theorem reverseScheduleTrace_direct_ready
    (graph done : EventGraph)
    (htrace : ReverseScheduleTrace graph done) :
    DirectReadyAlong [] done.reverse := by

  induction htrace with

  | empty =>
      trivial

  | @extend done event hprev hgraph hready ih =>

      have hlast :
          readyAfter
            (([] : EventGraph) ++ done.reverse)
            event = true := by
        simpa [readyAfter_reverse] using hready

      have hresult :=
        directReadyAlong_append_one
          [] done.reverse event ih hlast

      simpa only [List.reverse_cons] using hresult

/--
Every successfully computed topological schedule
satisfies the readiness check at every prefix.
-/
theorem topologicalEvents_direct_ready
    (graph schedule : EventGraph)
    (hschedule :
      topologicalEvents graph = some schedule) :
    DirectReadyAlong [] schedule := by

  have htrace :=
    topologicalEvents_has_trace
      graph schedule hschedule

  have hforward :=
    reverseScheduleTrace_direct_ready
      graph schedule.reverse htrace

  simpa using hforward


-- ============================================================
-- SV4. Every scheduled event was ready at its exact prefix
-- ============================================================

/--
Extract the readiness condition for an event occurring
after a particular prefix of a certified schedule.
-/
private theorem directReadyAlong_at_position
    (seen before after : EventGraph)
    (event : Event) :
    DirectReadyAlong seen
      (before ++ event :: after) →
    readyAfter (seen ++ before) event = true := by

  induction before generalizing seen with

  | nil =>
      intro htrace

      change
        readyAfter seen event = true ∧
        DirectReadyAlong
          (seen ++ [event]) after at htrace

      simpa using htrace.1

  | cons first rest ih =>
      intro htrace

      change
        readyAfter seen first = true ∧
        DirectReadyAlong
          (seen ++ [first])
          (rest ++ event :: after) at htrace

      have htail :=
        ih (seen ++ [first]) htrace.2

      simpa [List.append_assoc] using htail

/--
If an event occurs at a particular point in the
scheduler output, it passed the readiness check
against precisely the prefix preceding it.
-/
theorem topologicalEvents_ready_at_prefix
    (graph schedule before after : EventGraph)
    (event : Event)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after) :
    readyAfter before event = true := by

  have htrace :=
    topologicalEvents_direct_ready
      graph schedule hschedule

  rw [hsplit] at htrace

  have hready :=
    directReadyAlong_at_position
      [] before after event htrace

  simpa using hready


-- ============================================================
-- SV5. Every direct parent occurs earlier in the schedule
-- ============================================================

/--
For any scheduled event, every direct parent must
already appear in the preceding prefix.

This is an actual causal-ordering theorem, rather
than an assertion that the scheduler returned a list.
-/
theorem topologicalEvents_parents_in_prefix
    (graph schedule before after : EventGraph)
    (event : Event)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after) :
    ∀ parent,
      parent ∈ event.parents →
      ∃ earlier,
        earlier ∈ before ∧
        earlier.id = parent := by

  have hready :=
    topologicalEvents_ready_at_prefix
      graph schedule before after event
      hschedule hsplit

  have hparents :=
    readyAfter_direct_parents_seen
      before event hready

  have hall :
      ∀ parent ∈ event.parents,
        before.any
          (fun earlier => earlier.id == parent) = true := by
    simpa only [List.all_eq_true] using hparents

  intro parent hparent

  obtain ⟨earlier, hmem, hmatch⟩ :=
    (List.any_eq_true).mp
      (hall parent hparent)

  exact ⟨earlier, hmem,
    eventId_beq_implies_eq
      earlier.id parent hmatch⟩

/--
A scheduled event cannot reuse the ID of any event
appearing earlier in its execution prefix.
-/
theorem topologicalEvents_fresh_at_prefix
    (graph schedule before after : EventGraph)
    (event : Event)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after) :
    ∀ earlier,
      earlier ∈ before →
      earlier.id ≠ event.id := by

  have hready :=
    topologicalEvents_ready_at_prefix
      graph schedule before after event
      hschedule hsplit

  intro earlier hmem

  exact readyAfter_fresh_id
    before event hready earlier hmem


-- ============================================================
-- SV6. Every graph ID has a causally ready scheduled occurrence
-- ============================================================

/--
Any event belonging to a list can be located at some
prefix/suffix decomposition of that list.
-/
private theorem event_mem_has_split
    (events : EventGraph) (target : Event)
    (hmember : target ∈ events) :
    ∃ before after : EventGraph,
      events = before ++ target :: after := by

  induction events with

  | nil =>
      cases hmember

  | cons first rest ih =>
      rcases List.mem_cons.mp hmember with
        heq | hrest

      · subst target
        exact ⟨[], rest, rfl⟩

      · obtain ⟨before, after, hsplit⟩ :=
          ih hrest

        refine ⟨first :: before, after, ?_⟩
        simp [hsplit]

/--
Every source graph ID appears somewhere in a successful
schedule, and its occurrence passed the readiness check
against its actual preceding prefix.
-/
theorem topologicalEvents_id_has_ready_occurrence
    (graph schedule : EventGraph)
    (id : EventId)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hid : id ∈ graph.map Event.id) :
    ∃ before selected after,
      schedule = before ++ selected :: after ∧
      selected.id = id ∧
      readyAfter before selected = true := by

  have hscheduled :
      id ∈ schedule.map Event.id :=
    (topologicalEvents_exact_ids
      graph schedule hschedule id).mpr hid

  obtain ⟨selected, hmember, heq⟩ :=
    List.mem_map.mp hscheduled

  obtain ⟨before, after, hsplit⟩ :=
    event_mem_has_split schedule selected hmember

  exact ⟨before, selected, after,
    hsplit, heq,
    topologicalEvents_ready_at_prefix
      graph schedule before after selected
      hschedule hsplit⟩


-- ============================================================
-- SV7. Structural validity isolates replay execution failures
-- ============================================================

/--
A structurally valid graph has a schedule covering
every input ID, with a forward readiness certificate.

This combines the unconditional existence result
from StructuralProgress with our new exactness proofs.
-/
theorem structurallyValid_has_exact_ready_schedule
    (graph : EventGraph)
    (hvalid : StructurallyValid graph) :
    ∃ schedule,
      topologicalEvents graph = some schedule ∧
      (∀ id,
        id ∈ schedule.map Event.id ↔
        id ∈ graph.map Event.id) ∧
      DirectReadyAlong [] schedule := by

  obtain ⟨schedule, hschedule⟩ :=
    topologicalEvents_succeeds_of_structurallyValid
      graph hvalid

  exact ⟨schedule,
    hschedule,
    topologicalEvents_exact_ids
      graph schedule hschedule,
    topologicalEvents_direct_ready
      graph schedule hschedule⟩

/--
If the basic replay engine fails on a structurally
valid graph, scheduling cannot be responsible.

The failure must occur during the event replay fold:
either event preparation or application failed.
-/
theorem structurallyValid_replay_failure_in_fold
    (graph : EventGraph)
    (hvalid : StructurallyValid graph)
    (hfail :
      replayEgWalkerState graph = none) :
    ∃ schedule,
      topologicalEvents graph = some schedule ∧
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = none := by

  obtain ⟨schedule, hschedule⟩ :=
    topologicalEvents_succeeds_of_structurallyValid
      graph hvalid

  refine ⟨schedule, hschedule, ?_⟩

  unfold replayEgWalkerState at hfail

  cases hrun :
      schedule.foldlM
        (replayOneEvent graph) emptyReplayContext with

  | none =>
      rfl

  | some result =>
      simp [hschedule, hrun] at hfail

/--
The same failure localization applies to the
public identity-tagged replay interface.
-/
theorem structurallyValid_tagged_failure_in_fold
    (graph : EventGraph)
    (hvalid : StructurallyValid graph)
    (hfail :
      replayEgWalkerTagged graph = none) :
    ∃ schedule,
      topologicalEvents graph = some schedule ∧
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = none := by

  have hstate :
      replayEgWalkerState graph = none := by

    cases hrun : replayEgWalkerState graph with

    | none =>
        rfl

    | some state =>
        simp [replayEgWalkerTagged, hrun] at hfail

  exact structurallyValid_replay_failure_in_fold
    graph hvalid hstate

end EgWalker
