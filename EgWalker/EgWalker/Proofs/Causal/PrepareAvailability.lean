import EgWalker.Proofs.Causal.ClosureSaturation
import EgWalker.Proofs.Causal.Scheduling
import EgWalker.Proofs.Replay.CountPreconditions

/-!
# Availability of the causal prepare version

Our scheduler is complete and causally ordered. This module connects those
facts to the executable `parentVersionIds` / `prepareForEvent` code.

The key assertion is that, at the position of an event in a successful
schedule, every ID returned by the *computed* causal closure of its parents
has already been scheduled.

No `sorry` or new validity assumption is introduced.
-/

namespace EgWalker

-- ============================================================
-- PA1. The applied part of a ready trace is parent-closed
-- ============================================================

/-- Every direct parent of an event in a prefix is also in that prefix. -/
def ParentClosedPrefix (done : EventGraph) : Prop :=
  ∀ event, event ∈ done →
    ∀ parent, parent ∈ event.parents → parent ∈ done.map Event.id

private theorem parentClosedPrefix_empty :
    ParentClosedPrefix [] := by
  intro event hmem
  cases hmem

/-- Adding an event whose parents are already available preserves closure. -/
theorem parentClosedPrefix_append_ready
    (done : EventGraph) (event : Event)
    (hclosed : ParentClosedPrefix done)
    (hready : readyAfter done event = true) :
    ParentClosedPrefix (done ++ [event]) := by
  intro existing hexisting parent hparent
  rcases List.mem_append.mp hexisting with hdone | hlast
  · obtain ⟨previous, hprevious, heq⟩ :=
      List.mem_map.mp (hclosed existing hdone parent hparent)
    exact List.mem_map.mpr
      ⟨previous, List.mem_append.mpr (Or.inl hprevious), heq⟩
  · have heq : existing = event := by simpa using hlast
    subst existing
    have hall := readyAfter_direct_parents_seen done event hready
    have hone : ∀ p ∈ event.parents,
        done.any (fun previous => previous.id == p) = true := by
      simpa only [List.all_eq_true] using hall
    obtain ⟨previous, hprevious, hbeq⟩ :=
      (List.any_eq_true).mp (hone parent hparent)
    have hid : previous.id = parent :=
      eventId_beq_implies_eq previous.id parent hbeq
    exact List.mem_map.mpr
      ⟨previous, List.mem_append.mpr (Or.inl hprevious), hid⟩

/-- A prefix of a certified ready sequence is itself certified. -/
theorem directReadyAlong_prefix
    (seen before rest : EventGraph)
    (hready : DirectReadyAlong seen (before ++ rest)) :
    DirectReadyAlong seen before := by
  induction before generalizing seen with
  | nil =>
      trivial
  | cons event tail ih =>
      change readyAfter seen event = true ∧
        DirectReadyAlong (seen ++ [event]) (tail ++ rest) at hready
      change readyAfter seen event = true ∧
        DirectReadyAlong (seen ++ [event]) tail
      exact ⟨hready.1, ih (seen ++ [event]) hready.2⟩

/-- Every successfully certified portion has a parent-closed ending state. -/
theorem directReadyAlong_parent_closed
    (seen events : EventGraph)
    (hseen : ParentClosedPrefix seen)
    (hready : DirectReadyAlong seen events) :
    ParentClosedPrefix (seen ++ events) := by
  induction events generalizing seen with
  | nil =>
      simpa using hseen
  | cons event rest ih =>
      change readyAfter seen event = true ∧
        DirectReadyAlong (seen ++ [event]) rest at hready
      have hnext :=
        parentClosedPrefix_append_ready seen event hseen hready.1
      have hfinal := ih (seen ++ [event]) hnext hready.2
      simpa [List.append_assoc] using hfinal

/-- Every prefix of a successful topological schedule is parent-closed. -/
theorem topologicalEvents_prefix_parent_closed
    (graph schedule before after : EventGraph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ after) :
    ParentClosedPrefix before := by
  have hready := topologicalEvents_direct_ready graph schedule hschedule
  rw [hsplit] at hready
  have hbefore := directReadyAlong_prefix [] before after hready
  have hclosed := directReadyAlong_parent_closed
    [] before parentClosedPrefix_empty hbefore
  simpa using hclosed

-- ============================================================
-- PA2. Unique IDs identify the correct event in the source graph
-- ============================================================

/-- Previously executed IDs are closed under parent lookup in the *input
    graph*, not just in the scheduled events themselves. -/
theorem topologicalEvents_prefix_graph_closed
    (graph schedule before after : EventGraph)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ after) :
    GraphClosedIds graph (before.map Event.id) := by
  have hpref := topologicalEvents_prefix_parent_closed
    graph schedule before after hschedule hsplit
  intro event hevent hid parent hparent
  obtain ⟨selected, hselected, hselectedId⟩ :=
    List.mem_map.mp hid
  have hselectedGraph : selected ∈ graph := by
    apply topologicalEvents_only_input_events graph schedule selected hschedule
    rw [hsplit]
    exact List.mem_append.mpr (Or.inl hselected)
  have heq : selected = event :=
    graph_event_eq_of_id graph hvalid.1 selected event
      hselectedGraph hevent hselectedId
  subst selected
  exact hpref event hselected parent hparent

-- ============================================================
-- PA3. Expanding an ID set cannot escape a parent-closed superset
-- ============================================================

-- ============================================================
-- PA4. Every computed causal-closure ID remains in the prefix
-- ============================================================

-- ============================================================
-- PA5. The prepare-version availability check is guaranteed
-- ============================================================

private theorem causal_eventId_beq_self (id : EventId) :
    (id == id) = true := by
  cases id with
  | mk replica seq =>
      change (replica == replica && seq == seq) = true
      simp

/-- At the execution position of a scheduled event, the executable closure
    of all its causal parents refers exclusively to already applied IDs. -/
theorem topologicalEvents_parentVersion_available
    (graph schedule before after : EventGraph)
    (event : Event)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after) :
    (parentVersionIds graph event).all
      (fun id => before.any (fun earlier => earlier.id == id)) = true := by
  have hclosed : GraphClosedIds graph (before.map Event.id) :=
    topologicalEvents_prefix_graph_closed
      graph schedule before (event :: after) hvalid hschedule hsplit
  have hfrontier : ∀ id, id ∈ event.parents → id ∈ before.map Event.id := by
    intro id hid
    obtain ⟨earlier, hearlier, heq⟩ :=
      topologicalEvents_parents_in_prefix
        graph schedule before after event hschedule hsplit id hid
    exact List.mem_map.mpr ⟨earlier, hearlier, heq⟩
  have hclosure : ∀ id, id ∈ parentVersionIds graph event →
      id ∈ before.map Event.id := by
    intro id hid
    exact causalClosureIds_stays_in graph
      (before.map Event.id) event.parents hclosed hfrontier id
      (by simpa [parentVersionIds] using hid)
  apply List.all_eq_true.mpr
  intro id hid
  obtain ⟨earlier, hearlier, heq⟩ :=
    List.mem_map.mp (hclosure id hid)
  apply (List.any_eq_true).mpr
  refine ⟨earlier, hearlier, ?_⟩
  rw [heq]
  exact causal_eventId_beq_self id

-- ============================================================
-- PA6. Eliminate the parent-availability guard in event preparation
-- ============================================================

/-- On a structurally valid graph's actual topological schedule, preparing
    the next event is exactly the unguarded version-transition operation.
    The availability guard can no longer be the reason for failure. -/
theorem prepareForScheduledEvent_eq_change
    (graph schedule before after : EventGraph)
    (event : Event) (state : MergeState)
    (currentVersion : List EventId)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after) :
    prepareForEvent state graph before currentVersion event =
      changePrepareVersion state before currentVersion
        (parentVersionIds graph event) := by
  have havailable := topologicalEvents_parentVersion_available
    graph schedule before after event hvalid hschedule hsplit
  simp [prepareForEvent, havailable]

/-- For a scheduled event whose causal version matches the current prepare
    version, preparing is guaranteed to succeed without changing the state. -/
theorem prepareForScheduledEvent_same_version
    (graph schedule before after : EventGraph)
    (event : Event) (state : MergeState)
    (currentVersion : List EventId)
    (hvalid : StructurallyValid graph)
    (hschedule : topologicalEvents graph = some schedule)
    (hsplit : schedule = before ++ event :: after)
    (hsame : parentVersionIds graph event = currentVersion) :
    prepareForEvent state graph before currentVersion event = some state := by
  rw [prepareForScheduledEvent_eq_change
    graph schedule before after event state currentVersion
      hvalid hschedule hsplit]
  rw [hsame]
  exact changePrepareVersion_same_version state before currentVersion

end EgWalker
