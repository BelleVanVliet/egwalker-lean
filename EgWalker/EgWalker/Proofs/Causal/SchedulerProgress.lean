import EgWalker.Proofs.Causal.SchedulerSoundness

/-!
# Scheduler progress and conditional completeness

`Causal/SchedulerSoundness.lean` proves that *successful* schedules are well formed.
This module identifies the precise remaining existence question:
can a partially constructed causal schedule ever run out of ready events
before it has scheduled the whole graph?

We prove that a ready event is always found when one exists, that failure
produces a genuine blocked scheduler prefix, and that a no-stuck theorem
suffices to obtain a complete scheduler run and its correctness certificate.

The no-stuck property itself is derived from the finite graph's
`StructurallyValid` assumptions in `Causal/SchedulerValidity.lean`
(`structurallyValid_has_progress`); it is not an axiom.
-/

namespace EgWalker

-- ============================================================
-- SP1. A ready event cannot be lost by the candidate-selection fold
-- ============================================================

private def chooseReadyForProgress (done : EventGraph)
    (candidate : Option Event) (event : Event) : Option Event :=
  if readyAfter done event then
    match candidate with
    | none => some event
    | some old =>
        if eventIdLess event.id old.id then some event else candidate
  else candidate

/-- A fold step can return `none` only if its input candidate was `none`
    and the current event was not ready. -/
private theorem chooseReadyForProgress_none
    (done : EventGraph) (candidate : Option Event) (event : Event)
    (h : chooseReadyForProgress done candidate event = none) :
    candidate = none ∧ readyAfter done event = false := by
  cases hready : readyAfter done event with
  | false =>
      have hc : candidate = none := by
        simpa [chooseReadyForProgress, hready] using h
      exact ⟨hc, rfl⟩
  | true =>
      cases candidate with
      | none =>
          simp [chooseReadyForProgress, hready] at h
      | some old =>
          cases hless : eventIdLess event.id old.id with
          | false => simp [chooseReadyForProgress, hready, hless] at h
          | true => simp [chooseReadyForProgress, hready, hless] at h

/-- If the whole choice fold ends with `none`, every examined event
    was unready and the initial candidate was `none`. -/
private theorem chooseReadyFold_none
    (done events : EventGraph) (candidate : Option Event)
    (hfold : events.foldl (chooseReadyForProgress done) candidate = none) :
    candidate = none ∧
    (∀ event, event ∈ events → readyAfter done event = false) := by
  induction events generalizing candidate with
  | nil =>
      have hc : candidate = none := by simpa using hfold
      refine ⟨hc, ?_⟩
      intro event hmem
      cases hmem
  | cons head rest ih =>
      have htail :
          rest.foldl (chooseReadyForProgress done)
            (chooseReadyForProgress done candidate head) = none := by
        simpa only [List.foldl_cons] using hfold
      obtain ⟨hchoice, hrest⟩ :=
        ih (chooseReadyForProgress done candidate head) htail
      obtain ⟨hc, hhead⟩ :=
        chooseReadyForProgress_none done candidate head hchoice
      refine ⟨hc, ?_⟩
      intro event hmem
      rcases List.mem_cons.mp hmem with heq | hin
      · subst event
        exact hhead
      · exact hrest event hin

/-- If `nextReadyEvent` returns `none`, no input event is ready. -/
theorem nextReadyEvent_none_all_unready
    (graph done : EventGraph)
    (hchoice : nextReadyEvent graph done = none) :
    ∀ event, event ∈ graph → readyAfter done event = false := by
  have hfold :
      graph.foldl (chooseReadyForProgress done) none = none := by
    change graph.foldl (chooseReadyForProgress done) none = none at hchoice
    exact hchoice
  exact (chooseReadyFold_none done graph none hfold).2

/-- Whenever at least one graph event is ready, the scheduler's
    deterministic selector finds *some* ready event. -/
theorem nextReadyEvent_some_of_ready
    (graph done : EventGraph)
    (hready : ∃ event, event ∈ graph ∧ readyAfter done event = true) :
    ∃ chosen, nextReadyEvent graph done = some chosen := by
  obtain ⟨event, hmem, hreadyEvent⟩ := hready
  cases hchoice : nextReadyEvent graph done with
  | none =>
      have hunready :=
        nextReadyEvent_none_all_unready graph done hchoice event hmem
      rw [hreadyEvent] at hunready
      cases hunready
  | some chosen =>
      exact ⟨chosen, rfl⟩

-- ============================================================
-- SP2. The exact graph-theoretic progress condition
-- ============================================================

/-- No valid scheduler prefix can get stuck before graph.length events.
    This is the missing finite-DAG existence lemma: it should follow from
    `StructurallyValid`, but that implication is NOT assumed as proved. -/
def SchedulerHasProgress (graph : EventGraph) : Prop :=
  ∀ done, ReverseScheduleTrace graph done →
    done.length < graph.length →
    ∃ event, event ∈ graph ∧ readyAfter done event = true

/-- Match the executable scheduler's single iteration. -/
private def schedulerProgressStep (graph : EventGraph)
    (done : EventGraph) (_ : Nat) : Option EventGraph := do
  let event ← nextReadyEvent graph done
  return event :: done

-- ============================================================
-- SP3. No-stuck progress lifts through the whole finite fold
-- ============================================================

/-- Given progress at each certified unfinished prefix, every prescribed
    scheduler tick can run. We also preserve the verified readiness trace. -/
private theorem schedulerProgressFold_succeeds
    (graph : EventGraph) (ticks : List Nat) (start : EventGraph)
    (hprogress : SchedulerHasProgress graph)
    (htrace : ReverseScheduleTrace graph start)
    (hbudget : start.length + ticks.length ≤ graph.length) :
    ∃ finish,
      ticks.foldlM (schedulerProgressStep graph) start = some finish ∧
      ReverseScheduleTrace graph finish := by
  induction ticks generalizing start with
  | nil =>
      refine ⟨start, ?_, htrace⟩
      simp
  | cons tick rest ih =>
      have hshort : start.length < graph.length := by
        simp only [List.length_cons] at hbudget
        omega
      obtain ⟨candidate, hmember, hready⟩ :=
        hprogress start htrace hshort
      obtain ⟨chosen, hchoice⟩ :=
        nextReadyEvent_some_of_ready graph start
          ⟨candidate, hmember, hready⟩
      have hnewTrace : ReverseScheduleTrace graph (chosen :: start) :=
        ReverseScheduleTrace.extend chosen htrace
          (nextReadyEvent_in_graph graph start chosen hchoice)
          (nextReadyEvent_was_ready graph start chosen hchoice)
      have hnewBudget :
          (chosen :: start).length + rest.length ≤ graph.length := by
        simp only [List.length_cons] at *
        omega
      obtain ⟨finish, hrest, hfinishedTrace⟩ :=
        ih (chosen :: start) hnewTrace hnewBudget
      refine ⟨finish, ?_, hfinishedTrace⟩
      simp [List.foldlM_cons, schedulerProgressStep, hchoice, hrest]

-- ============================================================
-- SP4. A no-stuck graph always receives a complete schedule
-- ============================================================

/-- Conditional scheduler completeness. A certificate that no
    unfinished scheduler prefix is blocked suffices for successful
    execution of the real, bounded `topologicalEvents` function. -/
theorem topologicalEvents_succeeds_of_progress
    (graph : EventGraph)
    (hprogress : SchedulerHasProgress graph) :
    ∃ schedule, topologicalEvents graph = some schedule := by
  have hbudget :
      ([] : EventGraph).length + (List.range graph.length).length
        ≤ graph.length := by
    simp
  obtain ⟨finished, hrun, _⟩ :=
    schedulerProgressFold_succeeds graph (List.range graph.length)
      [] hprogress ReverseScheduleTrace.empty hbudget
  refine ⟨finished.reverse, ?_⟩
  change (do
    let result ←
      (List.range graph.length).foldlM (schedulerProgressStep graph)
        ([] : EventGraph)
    some result.reverse) = some finished.reverse
  simp [hrun]

/-- On a graph with scheduler progress, the returned schedule is not merely
    defined: it also has all four properties from ScheduleCorrectness. -/
theorem topologicalEvents_complete_certificate_of_progress
    (graph : EventGraph)
    (hprogress : SchedulerHasProgress graph) :
    ∃ schedule,
      topologicalEvents graph = some schedule ∧
      schedule.length = graph.length ∧
      (schedule.map Event.id).Nodup ∧
      (∀ event, event ∈ schedule → event ∈ graph) ∧
      ReverseScheduleTrace graph schedule.reverse := by
  obtain ⟨schedule, hschedule⟩ :=
    topologicalEvents_succeeds_of_progress graph hprogress
  obtain ⟨hlen, hunique, hsource, htrace⟩ :=
    topologicalEvents_success_certificate graph schedule hschedule
  exact ⟨schedule, hschedule, hlen, hunique, hsource, htrace⟩

-- ============================================================
-- SP5. An actual failure witnesses a blocked scheduler prefix
-- ============================================================

/-- If the finite scheduler fold fails, some reachable prefix must have
    reached a `nextReadyEvent = none` step. Its length is strictly smaller
    than the total number of events requested by the fold. -/
private theorem schedulerProgressFold_failure_witness
    (graph : EventGraph) (ticks : List Nat) (start : EventGraph)
    (hstart : ReverseScheduleTrace graph start)
    (hfail : ticks.foldlM (schedulerProgressStep graph) start = none) :
    ∃ stuck,
      ReverseScheduleTrace graph stuck ∧
      nextReadyEvent graph stuck = none ∧
      stuck.length < start.length + ticks.length := by
  induction ticks generalizing start with
  | nil =>
      simp at hfail
  | cons tick rest ih =>
      cases hnext : nextReadyEvent graph start with
      | none =>
          refine ⟨start, hstart, hnext, ?_⟩
          simp only [List.length_cons]
          omega
      | some chosen =>
          have htail :
              rest.foldlM (schedulerProgressStep graph)
                (chosen :: start) = none := by
            simpa [List.foldlM_cons, schedulerProgressStep, hnext]
              using hfail
          have htrace : ReverseScheduleTrace graph (chosen :: start) :=
            ReverseScheduleTrace.extend chosen hstart
              (nextReadyEvent_in_graph graph start chosen hnext)
              (nextReadyEvent_was_ready graph start chosen hnext)
          obtain ⟨stuck, hstuckTrace, hstuckChoice, hlength⟩ :=
            ih (chosen :: start) htrace htail
          refine ⟨stuck, hstuckTrace, hstuckChoice, ?_⟩
          simp only [List.length_cons] at *
          omega

/-- Failure diagnosis: if scheduling fails, there exists a certified
    reachable prefix that still has room for more events, yet every
    input event fails its readiness check at that prefix. -/
theorem topologicalEvents_failure_has_blocked_prefix
    (graph : EventGraph)
    (hfail : topologicalEvents graph = none) :
    ∃ stuck,
      ReverseScheduleTrace graph stuck ∧
      stuck.length < graph.length ∧
      (∀ event, event ∈ graph → readyAfter stuck event = false) := by
  have hfailFold :
      (List.range graph.length).foldlM
        (schedulerProgressStep graph) ([] : EventGraph) = none := by
    change (do
      let result ←
        (List.range graph.length).foldlM
          (schedulerProgressStep graph) ([] : EventGraph)
      some result.reverse) = none at hfail
    cases hrun :
        (List.range graph.length).foldlM
          (schedulerProgressStep graph) ([] : EventGraph) with
    | none => rfl
    | some finished => simp [hrun] at hfail
  obtain ⟨stuck, htrace, hchoice, hlength⟩ :=
    schedulerProgressFold_failure_witness graph
      (List.range graph.length) [] ReverseScheduleTrace.empty hfailFold
  refine ⟨stuck, htrace, ?_, ?_⟩
  · simpa using hlength
  · exact nextReadyEvent_none_all_unready graph stuck hchoice

-- ============================================================
-- SP6. Progress is exactly the absence of stuck certified prefixes
-- ============================================================

/-- Our mathematical progress condition is equivalent to an operational
    guarantee that the real selector never returns `none` on a certified,
    unfinished scheduler prefix. -/
theorem schedulerHasProgress_iff_no_blocked_trace
    (graph : EventGraph) :
    SchedulerHasProgress graph ↔
      (∀ done, ReverseScheduleTrace graph done →
        done.length < graph.length →
        nextReadyEvent graph done ≠ none) := by
  constructor
  · intro hprogress done htrace hshort hnone
    obtain ⟨candidate, hmem, hready⟩ :=
      hprogress done htrace hshort
    obtain ⟨chosen, hchoice⟩ :=
      nextReadyEvent_some_of_ready graph done
        ⟨candidate, hmem, hready⟩
    rw [hnone] at hchoice
    cases hchoice
  · intro hprogress done htrace hshort
    have hnotnone := hprogress done htrace hshort
    cases hnext : nextReadyEvent graph done with
    | none =>
        exact False.elim (hnotnone hnext)
    | some chosen =>
        exact ⟨chosen,
          nextReadyEvent_in_graph graph done chosen hnext,
          nextReadyEvent_was_ready graph done chosen hnext⟩

/-!
## The remaining step (historical note; now proved)

The crucial next theorem was:

  ∀ graph, StructurallyValid graph → SchedulerHasProgress graph

It must be proved from `UniqueIds`, `ValidParents`, and `Acyclic`.
We do not assert it as an axiom or smuggle it into the definition of
structural validity. Once established, `topologicalEvents_succeeds_of_progress`
will yield unconditional scheduler completeness for structurally valid graphs.

*Resolved:* `structurallyValid_has_progress` and
`topologicalEvents_succeeds_of_structurallyValid` (`Causal/SchedulerValidity.lean`).
-/

end EgWalker
