import EgWalker.Proofs.Basic.EventGraphLemmas
import EgWalker.Proofs.Causal.SchedulerProgress

/-!
# Structural validity implies scheduler progress

A finite event graph with unique IDs, existing parents, and no causal cycles
cannot get stuck while unprocessed events remain.

The key construction is a finite rank: the number of graph IDs that causally
precede a given ID. Every direct parent has strictly smaller rank. Strong
induction therefore finds a ready event whenever an unprocessed event exists.

No additional validity axiom, success assumption, or `sorry` is introduced.
-/

namespace EgWalker

-- ============================================================
-- ST1. Boolean event-ID comparisons reflect logical equality
-- ============================================================

private theorem structural_eventId_beq_iff (a b : EventId) :
    (a == b) = true ↔ a = b := by
  cases a with
  | mk ar as =>
      cases b with
      | mk br bs =>
          constructor
          · intro h
            change (ar == br && as == bs) = true at h
            have hrep : (ar == br) = true := by
              cases hb : ar == br with
              | false => simp [hb] at h
              | true => rfl
            have hseq : (as == bs) = true := by
              cases hs : as == bs with
              | false => simp [hs] at h
              | true => rfl
            have hr : ar = br := by simpa using hrep
            have hs : as = bs := by simpa using hseq
            subst br
            subst bs
            rfl
          · intro h
            have hr : ar = br := congrArg EventId.replica h
            have hs : as = bs := congrArg EventId.seq h
            subst br
            subst bs
            change (ar == ar && as == as) = true
            simp

/-- An ID occurs in `done` exactly when the Boolean ID lookup finds it. -/
private theorem structural_any_id_iff (done : EventGraph) (id : EventId) :
    done.any (fun previous => previous.id == id) = true ↔
      id ∈ done.map Event.id := by
  constructor
  · intro h
    obtain ⟨previous, hmem, hbeq⟩ := (List.any_eq_true).mp h
    exact List.mem_map.mpr
      ⟨previous, hmem, (structural_eventId_beq_iff previous.id id).mp hbeq⟩
  · intro h
    obtain ⟨previous, hmem, heq⟩ := List.mem_map.mp h
    exact (List.any_eq_true).mpr
      ⟨previous, hmem, (structural_eventId_beq_iff previous.id id).mpr heq⟩

/-- A missing ID forces the corresponding Boolean lookup to return false. -/
private theorem structural_any_id_false
    (done : EventGraph) (id : EventId)
    (hmissing : id ∉ done.map Event.id) :
    done.any (fun previous => previous.id == id) = false := by
  cases h : done.any (fun previous => previous.id == id) with
  | false => rfl
  | true =>
      exact False.elim (hmissing ((structural_any_id_iff done id).mp h))

-- ============================================================
-- ST2. Finite causal-predecessor rank
-- ============================================================

/-- The list of IDs in the graph that causally precede `target`.
    It is a mathematical ranking device, not an executable replay operation. -/
noncomputable def structuralAncestorIds
    (graph : EventGraph) (target : EventId) : List EventId := by
  classical
  exact (graph.map Event.id).filter
    (fun id => decide (HappensBefore graph id target))

private theorem structuralAncestorIds_mem
    (graph : EventGraph) (target id : EventId) :
    id ∈ structuralAncestorIds graph target ↔
      id ∈ graph.map Event.id ∧ HappensBefore graph id target := by
  classical
  simp [structuralAncestorIds]

/-- A unique-ID graph has no repeated IDs in any ancestor list. -/
private theorem structuralAncestorIds_nodup
    (graph : EventGraph) (target : EventId)
    (hunique : UniqueIds graph) :
    (structuralAncestorIds graph target).Nodup := by
  classical
  exact List.Sublist.nodup
    (filter_preserves_sublist (graph.map Event.id)
      (fun id => decide (HappensBefore graph id target)))
    hunique

/-- Causal predecessors of a parent are also predecessors of its child. -/
private theorem structuralAncestorIds_subset
    (graph : EventGraph) (parent child : EventId)
    (hbefore : HappensBefore graph parent child) :
    structuralAncestorIds graph parent ⊆
      structuralAncestorIds graph child := by
  intro id hmem
  obtain ⟨hgraph, hcausal⟩ :=
    (structuralAncestorIds_mem graph parent id).mp hmem
  exact (structuralAncestorIds_mem graph child id).mpr
    ⟨hgraph, HappensBefore.trans hcausal hbefore⟩

/-- A causal parent has *strictly fewer* causal ancestors than its child.
    This is where acyclicity and finiteness do the essential work. -/
theorem structuralAncestorRank_strict
    (graph : EventGraph)
    (hvalid : StructurallyValid graph)
    (parent child : EventId)
    (hparent : parent ∈ graph.map Event.id)
    (hbefore : HappensBefore graph parent child) :
    (structuralAncestorIds graph parent).length <
      (structuralAncestorIds graph child).length := by
  obtain ⟨parentEvent, hparentEvent, hparentId⟩ :=
    List.mem_map.mp hparent
  have hnoloop : ¬ HappensBefore graph parent parent := by
    intro hloop
    have hc : HappensBefore graph parentEvent.id parentEvent.id := by
      simpa [hparentId] using hloop
    exact (hvalid.2.2 parentEvent hparentEvent) hc
  have hnotin : parent ∉ structuralAncestorIds graph parent := by
    intro hmem
    exact hnoloop
      ((structuralAncestorIds_mem graph parent parent).mp hmem).2
  have hparentInChild : parent ∈ structuralAncestorIds graph child :=
    (structuralAncestorIds_mem graph child parent).mpr ⟨hparent, hbefore⟩
  have hsubset :=
    structuralAncestorIds_subset graph parent child hbefore
  have hnodup :
      (parent :: structuralAncestorIds graph parent).Nodup :=
    (List.nodup_cons).mpr
      ⟨hnotin, structuralAncestorIds_nodup graph parent hvalid.1⟩
  have hstrictSubset :
      (parent :: structuralAncestorIds graph parent) ⊆
        structuralAncestorIds graph child := by
    intro id hmem
    rcases List.mem_cons.mp hmem with heq | hrest
    · subst id
      exact hparentInChild
    · exact hsubset hrest
  have hlength :=
    List.Nodup.length_le_of_subset hnodup hstrictSubset
  simp only [List.length_cons] at hlength
  omega

-- ============================================================
-- ST3. A short visited list leaves at least one ID unvisited
-- ============================================================

-- ============================================================
-- ST4. A missing event has a ready missing causal predecessor
-- ============================================================

/-- Strong induction on causal-ancestor count.
    If an event has not been visited, either it is ready now, or it has
    an unvisited direct parent with a strictly smaller ancestor rank. -/
private theorem structural_ready_by_rank
    (graph done : EventGraph)
    (hvalid : StructurallyValid graph) :
    ∀ n : Nat, ∀ event : Event,
      (structuralAncestorIds graph event.id).length = n →
      event ∈ graph →
      event.id ∉ done.map Event.id →
      ∃ ready, ready ∈ graph ∧ readyAfter done ready = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro event hrank hevent hmissing
      classical
      by_cases hall :
          ∀ parent, parent ∈ event.parents →
            parent ∈ done.map Event.id
      · have hself :
            done.any (fun old => old.id == event.id) = false :=
          structural_any_id_false done event.id hmissing
        have hparents :
            event.parents.all
              (fun parent => done.any (fun old => old.id == parent)) = true := by
          apply List.all_eq_true.mpr
          intro parent hparent
          exact (structural_any_id_iff done parent).mpr
            (hall parent hparent)
        refine ⟨event, hevent, ?_⟩
        simp [readyAfter, hself, hparents]
      · have hmissingParent :
            ∃ parent, parent ∈ event.parents ∧
              parent ∉ done.map Event.id := by
          by_cases hfound :
              ∃ parent, parent ∈ event.parents ∧
                parent ∉ done.map Event.id
          · exact hfound
          · have hall' :
                ∀ parent, parent ∈ event.parents →
                  parent ∈ done.map Event.id := by
              intro parent hparent
              by_cases hmember : parent ∈ done.map Event.id
              · exact hmember
              · exact False.elim (hfound ⟨parent, hparent, hmember⟩)
            exact False.elim (hall hall')
        obtain ⟨parentId, hparent, hnotdone⟩ := hmissingParent
        obtain ⟨parentEvent, hparentGraph, hparentId⟩ :=
          hvalid.2.1 event hevent parentId hparent
        have hparentMember : parentEvent.id ∈ graph.map Event.id :=
          List.mem_map.mpr ⟨parentEvent, hparentGraph, rfl⟩
        have hcausal :
            HappensBefore graph parentEvent.id event.id := by
          apply HappensBefore.direct
          exact ⟨event, hevent, rfl, by simpa [hparentId] using hparent⟩
        have hrankStrict := structuralAncestorRank_strict
          graph hvalid parentEvent.id event.id hparentMember hcausal
        have hlt :
            (structuralAncestorIds graph parentEvent.id).length < n := by
          rw [← hrank]
          exact hrankStrict
        have hparentMissing :
            parentEvent.id ∉ done.map Event.id := by
          simpa [hparentId] using hnotdone
        exact ih _ hlt parentEvent rfl hparentGraph hparentMissing

-- ============================================================
-- ST5. Structural validity discharges the no-stuck obligation
-- ============================================================

/-- Every short visited history has a ready event in a structurally
    valid graph. This statement is stronger than scheduler progress:
    it does not assume the visited history was produced by the scheduler. -/
theorem structurallyValid_has_ready_of_short
    (graph done : EventGraph)
    (hvalid : StructurallyValid graph)
    (hshort : done.length < graph.length) :
    ∃ event, event ∈ graph ∧ readyAfter done event = true := by
  obtain ⟨event, hevent, hmissing⟩ :=
    structural_unprocessed_event_exists graph done hvalid.1 hshort
  exact structural_ready_by_rank graph done hvalid
    (structuralAncestorIds graph event.id).length
    event rfl hevent hmissing

/-- The missing implication from ScheduleCompleteness:
    structural graph validity guarantees that no unfinished scheduler
    prefix is blocked. No additional progress premise is needed. -/
theorem structurallyValid_has_progress
    (graph : EventGraph)
    (hvalid : StructurallyValid graph) :
    SchedulerHasProgress graph := by
  intro done _ hshort
  exact structurallyValid_has_ready_of_short graph done hvalid hshort

-- ============================================================
-- ST6. Unconditional scheduler completeness for valid graphs
-- ============================================================

/-- A structurally valid finite graph always has a complete schedule. -/
theorem topologicalEvents_succeeds_of_structurallyValid
    (graph : EventGraph)
    (hvalid : StructurallyValid graph) :
    ∃ schedule, topologicalEvents graph = some schedule := by
  exact topologicalEvents_succeeds_of_progress graph
    (structurallyValid_has_progress graph hvalid)

/-- Structural validity supplies a successful schedule together with
    the already proved length, uniqueness, source, and readiness facts. -/
theorem topologicalEvents_structurallyValid_certificate
    (graph : EventGraph)
    (hvalid : StructurallyValid graph) :
    ∃ schedule,
      topologicalEvents graph = some schedule ∧
      schedule.length = graph.length ∧
      (schedule.map Event.id).Nodup ∧
      (∀ event, event ∈ schedule → event ∈ graph) ∧
      ReverseScheduleTrace graph schedule.reverse := by
  exact topologicalEvents_complete_certificate_of_progress graph
    (structurallyValid_has_progress graph hvalid)

end EgWalker
