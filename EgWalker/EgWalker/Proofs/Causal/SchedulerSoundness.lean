import EgWalker.ReplaySchedule

/-!
# Correctness of the executable topological scheduler

These results concern `topologicalEvents` itself. In particular, they do not
assume that edit replay succeeded. A successful scheduler traversal must
select events from its input graph, never select an ID twice, and wait until
an event's direct parents are in the already selected prefix.

The converse (that structural validity guarantees scheduler success) is proved
in `Causal/SchedulerProgress.lean` and `Causal/SchedulerValidity.lean`.
-/

namespace EgWalker

-- ============================================================
-- SC1. Capture the choice made by the existing scheduler
-- ============================================================

private def chooseReady (done : EventGraph)
    (candidate : Option Event) (event : Event) : Option Event :=
  if readyAfter done event then
    match candidate with
    | none => some event
    | some old =>
        if eventIdLess event.id old.id then some event else candidate
  else candidate

/-- A candidate chosen by one fold step is either the previous candidate,
    or the current event (which must have been ready). -/
private theorem chooseReady_keeps_good
    (done : EventGraph) (candidate : Option Event) (event : Event)
    (P : Event → Prop)
    (hcandidate : ∀ e, candidate = some e → P e)
    (hevent : readyAfter done event = true → P event) :
    ∀ selected, chooseReady done candidate event = some selected → P selected := by
  intro selected hselected
  cases hready : readyAfter done event with
  | false =>
      have hsame : candidate = some selected := by
        simpa [chooseReady, hready] using hselected
      exact hcandidate selected hsame
  | true =>
      cases candidate with
      | none =>
          have heq : event = selected := by
            simpa [chooseReady, hready] using hselected
          rw [← heq]
          exact hevent hready
      | some previous =>
          cases hless : eventIdLess event.id previous.id with
          | false =>
              have heq : some previous = some selected := by
                simpa [chooseReady, hready, hless] using hselected
              exact hcandidate selected heq
          | true =>
              have heq : event = selected := by
                simpa [chooseReady, hready, hless] using hselected
              rw [← heq]
              exact hevent hready

/-- If a property holds for each ready event in a list and for the starting
    candidate, it also holds for the successful final choice. -/
private theorem chooseReady_fold_keeps_good
    (done events : EventGraph) (P : Event → Prop) :
    ∀ (candidate : Option Event),
      (∀ e, candidate = some e → P e) →
      (∀ e, e ∈ events → readyAfter done e = true → P e) →
      ∀ selected,
        events.foldl (chooseReady done) candidate = some selected →
        P selected := by
  induction events with
  | nil =>
      intro candidate hcandidate _ selected hresult
      have hsame : candidate = some selected := by
        simpa using hresult
      exact hcandidate selected hsame
  | cons event rest ih =>
      intro candidate hcandidate hevents selected hresult
      have hnext : ∀ e,
          chooseReady done candidate event = some e → P e :=
        chooseReady_keeps_good done candidate event P hcandidate
          (hevents event (by simp))
      have hrest : ∀ e, e ∈ rest → readyAfter done e = true → P e := by
        intro e hmem hready
        exact hevents e (by simp [hmem]) hready
      have htail :
          rest.foldl (chooseReady done)
            (chooseReady done candidate event) = some selected := by
        simpa only [List.foldl_cons] using hresult
      exact ih (chooseReady done candidate event) hnext hrest selected htail

-- ============================================================
-- SC2. Every choice comes from the graph and was ready
-- ============================================================

/-- Selecting `some event` can never manufacture an event outside the graph. -/
theorem nextReadyEvent_in_graph
    (graph done : EventGraph) (event : Event)
    (hnext : nextReadyEvent graph done = some event) :
    event ∈ graph := by
  have hfold : graph.foldl (chooseReady done) none = some event := by
    change graph.foldl (chooseReady done) none = some event at hnext
    exact hnext
  exact chooseReady_fold_keeps_good done graph
    (fun e => e ∈ graph) none
    (by intro e h; cases h)
    (by intro e hmem _; exact hmem)
    event hfold

/-- Any selected event was ready *before* it was added to the visited list. -/
theorem nextReadyEvent_was_ready
    (graph done : EventGraph) (event : Event)
    (hnext : nextReadyEvent graph done = some event) :
    readyAfter done event = true := by
  have hfold : graph.foldl (chooseReady done) none = some event := by
    change graph.foldl (chooseReady done) none = some event at hnext
    exact hnext
  exact chooseReady_fold_keeps_good done graph
    (fun e => readyAfter done e = true) none
    (by intro e h; cases h)
    (by intro e _ hready; exact hready)
    event hfold

-- ============================================================
-- SC3. Readiness means no duplicate and all direct parents seen
-- ============================================================

/-- The scheduler's readiness check rejects an already selected ID. -/
theorem readyAfter_id_not_seen
    (done : EventGraph) (event : Event)
    (hready : readyAfter done event = true) :
    done.any (fun previous => previous.id == event.id) = false := by
  unfold readyAfter at hready
  cases hseen : done.any (fun previous => previous.id == event.id) with
  | false => rfl
  | true => simp [hseen] at hready

/-- The scheduler's readiness check verifies *every direct parent*. -/
theorem readyAfter_direct_parents_seen
    (done : EventGraph) (event : Event)
    (hready : readyAfter done event = true) :
    event.parents.all
      (fun parent => done.any (fun previous => previous.id == parent)) = true := by
  unfold readyAfter at hready
  cases hseen : done.any (fun previous => previous.id == event.id) with
  | false => simpa [hseen] using hready
  | true => simp [hseen] at hready

/-- Reflexivity of the generated Boolean equality on event IDs. -/
private theorem eventId_beq_self (id : EventId) : (id == id) = true := by
  cases id with
  | mk replica seq =>
      change (replica == replica && seq == seq) = true
      simp

/-- Membership of an event gives a successful ID lookup by `List.any`. -/
private theorem any_event_id_of_mem
    (events : EventGraph) (old : Event) (id : EventId) :
    old ∈ events → old.id = id →
      events.any (fun e => e.id == id) = true := by
  induction events with
  | nil =>
      intro hmem _
      cases hmem
  | cons head rest ih =>
      intro hmem hid
      rcases List.mem_cons.mp hmem with hhead | hrest
      · subst old
        have hself : (id == id) = true := eventId_beq_self id
        simp [hid, hself]
      · have htail := ih hrest hid
        simp [htail]

/-- A ready event's ID is distinct from every ID already selected. -/
theorem readyAfter_fresh_id
    (done : EventGraph) (event : Event)
    (hready : readyAfter done event = true)
    (old : Event) (hold : old ∈ done) :
    old.id ≠ event.id := by
  intro heq
  have hfound : done.any (fun e => e.id == event.id) = true :=
    any_event_id_of_mem done old event.id hold heq
  have hmissing := readyAfter_id_not_seen done event hready
  rw [hmissing] at hfound
  cases hfound

-- ============================================================
-- SC4. A proof certificate for the reversed scheduler traversal
-- ============================================================

/-- The scheduler accumulates events in reverse order. Each extension
    certifies that its new event came from the graph and was ready
    relative to all previously selected events. -/
inductive ReverseScheduleTrace (graph : EventGraph) : EventGraph → Prop where
  | empty : ReverseScheduleTrace graph []
  | extend {done : EventGraph} (event : Event)
      (hprev : ReverseScheduleTrace graph done)
      (hgraph : event ∈ graph)
      (hready : readyAfter done event = true) :
      ReverseScheduleTrace graph (event :: done)

/-- A one-tick scheduler action, expressed separately for fold induction. -/
private def schedulerTick (graph : EventGraph)
    (done : EventGraph) (_ : Nat) : Option EventGraph := do
  let event ← nextReadyEvent graph done
  return event :: done

/-- Any successful sequence of scheduler ticks preserves the trace
    certificate accumulated so far. -/
private theorem schedulerTicks_trace
    (graph : EventGraph) (ticks : List Nat)
    (start finish : EventGraph)
    (hstart : ReverseScheduleTrace graph start)
    (hrun : ticks.foldlM (schedulerTick graph) start = some finish) :
    ReverseScheduleTrace graph finish := by
  induction ticks generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hstart
  | cons tick rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hnext : nextReadyEvent graph start with
      | none =>
          simp [schedulerTick, hnext] at hrun
      | some event =>
          have htail : rest.foldlM (schedulerTick graph)
              (event :: start) = some finish := by
            simpa [schedulerTick, hnext] using hrun
          have htrace : ReverseScheduleTrace graph (event :: start) :=
            ReverseScheduleTrace.extend event hstart
              (nextReadyEvent_in_graph graph start event hnext)
              (nextReadyEvent_was_ready graph start event hnext)
          exact ih (event :: start) htrace htail

/-- Successful topological scheduling has a verified step-by-step
    readiness certificate, independent of whether edit replay succeeds. -/
theorem topologicalEvents_has_trace
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    ReverseScheduleTrace graph schedule.reverse := by
  have hconverted :
      (do
        let reversed ←
          (List.range graph.length).foldlM (schedulerTick graph)
            ([] : EventGraph)
        some reversed.reverse) = some schedule := by
    change (do
      let reversed ←
        (List.range graph.length).foldlM (schedulerTick graph)
          ([] : EventGraph)
      some reversed.reverse) = some schedule at hschedule
    exact hschedule
  cases hfold :
      (List.range graph.length).foldlM (schedulerTick graph)
        ([] : EventGraph) with
  | none =>
      simp [hfold] at hconverted
  | some reversed =>
      have heq : reversed.reverse = schedule := by
        simpa [hfold] using hconverted
      have htrace := schedulerTicks_trace graph (List.range graph.length)
        [] reversed ReverseScheduleTrace.empty hfold
      rw [← heq]
      simpa using htrace

-- ============================================================
-- SC5. Consequences for successful schedules
-- ============================================================

/-- Every event in a verified reversed trace came from the source graph. -/
theorem reverseScheduleTrace_in_graph
    (graph done : EventGraph)
    (htrace : ReverseScheduleTrace graph done) :
    ∀ event, event ∈ done → event ∈ graph := by
  induction htrace with
  | empty =>
      intro event hmem
      cases hmem
  | extend event hprev hgraph hready ih =>
      intro selected hmem
      rcases List.mem_cons.mp hmem with hhead | hrest
      · subst selected
        exact hgraph
      · exact ih selected hrest

/-- All scheduled events belong to the original input graph. -/
theorem topologicalEvents_only_input_events
    (graph schedule : EventGraph) (event : Event)
    (hschedule : topologicalEvents graph = some schedule)
    (hmember : event ∈ schedule) :
    event ∈ graph := by
  have htrace := topologicalEvents_has_trace graph schedule hschedule
  have hreverse : event ∈ schedule.reverse := by
    simpa using hmember
  exact reverseScheduleTrace_in_graph graph schedule.reverse
    htrace event hreverse

/-- Every reversed trace contains pairwise distinct event IDs. -/
theorem reverseScheduleTrace_unique_ids
    (graph done : EventGraph)
    (htrace : ReverseScheduleTrace graph done) :
    (done.map Event.id).Nodup := by
  induction htrace with
  | empty =>
      simp
  | @extend done event hprev hgraph hready ih =>
      have hfresh : event.id ∉ done.map Event.id := by
        intro hmem
        obtain ⟨old, hold, hid⟩ := List.mem_map.mp hmem
        exact (readyAfter_fresh_id done event hready old hold) hid
      change (event.id :: done.map Event.id).Nodup
      exact (List.nodup_cons).2 ⟨hfresh, ih⟩

/-- The successful output contains no repeated event IDs, even before
    replaying any insertions or deletions. -/
theorem topologicalEvents_unique_ids
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    (schedule.map Event.id).Nodup := by
  have htrace := topologicalEvents_has_trace graph schedule hschedule
  have hnodup := reverseScheduleTrace_unique_ids
    graph schedule.reverse htrace
  have hreverse : ((schedule.map Event.id).reverse).Nodup := by
    simpa only [List.map_reverse] using hnodup
  have hflipped :
      (schedule.map Event.id).Pairwise (fun a b => b ≠ a) :=
    List.pairwise_reverse.mp hreverse
  exact hflipped.imp (fun h => Ne.symm h)

-- ============================================================
-- SC6. The scheduler produces exactly graph.length events on success
-- ============================================================

/-- Each successful scheduler tick adds exactly one event. -/
private theorem schedulerTicks_length
    (graph : EventGraph) (ticks : List Nat)
    (start finish : EventGraph)
    (hrun : ticks.foldlM (schedulerTick graph) start = some finish) :
    finish.length = start.length + ticks.length := by
  induction ticks generalizing start with
  | nil =>
      simp only [List.foldlM_nil] at hrun
      cases hrun
      simp
  | cons tick rest ih =>
      simp only [List.foldlM_cons] at hrun
      cases hnext : nextReadyEvent graph start with
      | none =>
          simp [schedulerTick, hnext] at hrun
      | some event =>
          have htail : rest.foldlM (schedulerTick graph)
              (event :: start) = some finish := by
            simpa [schedulerTick, hnext] using hrun
          have hlen := ih (event :: start) htail
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hlen

/-- A successful scheduler output has exactly one slot for every event
    in the input graph. -/
theorem topologicalEvents_length
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    schedule.length = graph.length := by
  have hconverted :
      (do
        let reversed ←
          (List.range graph.length).foldlM (schedulerTick graph)
            ([] : EventGraph)
        some reversed.reverse) = some schedule := by
    change (do
      let reversed ←
        (List.range graph.length).foldlM (schedulerTick graph)
          ([] : EventGraph)
      some reversed.reverse) = some schedule at hschedule
    exact hschedule
  cases hfold :
      (List.range graph.length).foldlM (schedulerTick graph)
        ([] : EventGraph) with
  | none =>
      simp [hfold] at hconverted
  | some reversed =>
      have heq : reversed.reverse = schedule := by
        simpa [hfold] using hconverted
      have hlen := schedulerTicks_length
        graph (List.range graph.length) [] reversed hfold
      calc
        schedule.length = reversed.reverse.length := by rw [heq]
        _ = reversed.length := by simp
        _ = graph.length := by simpa using hlen

-- ============================================================
-- SC7. A bundled certificate for the executable scheduler
-- ============================================================

/-- On success, the algorithm returns exactly graph.length distinct IDs
    selected from the graph, with a readiness certificate for each step.

    This is intentionally not yet the converse theorem asserting that
    all structurally valid graphs succeed; that requires completeness. -/
theorem topologicalEvents_success_certificate
    (graph schedule : EventGraph)
    (hschedule : topologicalEvents graph = some schedule) :
    schedule.length = graph.length ∧
    (schedule.map Event.id).Nodup ∧
    (∀ event, event ∈ schedule → event ∈ graph) ∧
    ReverseScheduleTrace graph schedule.reverse := by
  exact ⟨
    topologicalEvents_length graph schedule hschedule,
    topologicalEvents_unique_ids graph schedule hschedule,
    (fun event hmem =>
      topologicalEvents_only_input_events graph schedule event hschedule hmem),
    topologicalEvents_has_trace graph schedule hschedule
  ⟩

end EgWalker
