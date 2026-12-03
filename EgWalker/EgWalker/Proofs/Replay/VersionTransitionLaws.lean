import EgWalker.Proofs.Causal.PrepareCountLaws
import EgWalker.Proofs.Replay.CountTransitionLaws

/-!
# VersionTransitionLaws

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Local prepare-count updates of retreat and advance

The four executable event transitions update one insertion record's
prepare count and preserve the recorded deletion table. They do not
change the merged effect document.

This file establishes their concrete update shapes. It does NOT assume
the universal version-indexed preservation laws from PrepareInvariant;
those require correct version membership and causal closure.
-/

-- ============================================================
-- LC1. Retiring an insertion sets its prepare count to zero
-- ============================================================

theorem retreatAppliedInsertion_count_rule
    (state after : MergeState)
    (id : EventId) (parents : List EventId)
    (index : Nat) (value : Char)
    (hstep : retreatAppliedEvent state
      { id := id, parents := parents, op := .insert index value } = some after) :
    ∃ item : MergeItem,
      findMergeItem state.items id = some item ∧
      after.items = state.items.map (fun x =>
        if x.id == item.id then { item with prepareCount := 0 } else x) ∧
      after.deletions = state.deletions := by
  cases hfind : findMergeItem state.items id with
  | none =>
      simp [retreatAppliedEvent, retreatInsertion, hfind] at hstep
  | some item =>
      cases hitems : retreatInsertion state.items id with
      | none =>
          simp [retreatAppliedEvent, hitems] at hstep
      | some items =>
          have hshape := retreatInsertion_exact_update
            state.items items id item hfind hitems
          simp [retreatAppliedEvent, hitems] at hstep
          cases hstep
          exact ⟨item, rfl, hshape, rfl⟩

-- ============================================================
-- LC2. Reintroducing an insertion sets its prepare count to one
-- ============================================================

theorem advanceAppliedInsertion_count_rule
    (state after : MergeState)
    (id : EventId) (parents : List EventId)
    (index : Nat) (value : Char)
    (hstep : advanceAppliedEvent state
      { id := id, parents := parents, op := .insert index value } = some after) :
    ∃ item : MergeItem,
      findMergeItem state.items id = some item ∧
      after.items = state.items.map (fun x =>
        if x.id == item.id then { item with prepareCount := 1 } else x) ∧
      after.deletions = state.deletions := by
  cases hfind : findMergeItem state.items id with
  | none =>
      simp [advanceAppliedEvent, advanceInsertion, hfind] at hstep
  | some item =>
      cases hitems : advanceInsertion state.items id with
      | none =>
          simp [advanceAppliedEvent, hitems] at hstep
      | some items =>
          have hshape := advanceInsertion_exact_update
            state.items items id item hfind hitems
          simp [advanceAppliedEvent, hitems] at hstep
          cases hstep
          exact ⟨item, rfl, hshape, rfl⟩

-- ============================================================
-- LC3. Retiring a recorded deletion decrements its target's count
-- ============================================================

theorem retreatAppliedDeletion_count_rule
    (state after : MergeState)
    (id : EventId) (parents : List EventId) (index : Nat)
    (hstep : retreatAppliedEvent state
      { id := id, parents := parents, op := .delete index } = some after) :
    ∃ target : EventId, ∃ item : MergeItem,
      recordedDeletionTarget state id = some target ∧
      findMergeItem state.items target = some item ∧
      after.items = state.items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := item.prepareCount - 1 } else x) ∧
      after.deletions = state.deletions := by
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [retreatAppliedEvent, retreatRecordedDeletion, htarget] at hstep
  | some target =>
      cases hfind : findMergeItem state.items target with
      | none =>
          simp [retreatAppliedEvent, retreatRecordedDeletion,
            retreatDeletion, htarget, hfind] at hstep
      | some item =>
          cases hitems : retreatDeletion state.items target with
          | none =>
              simp [retreatAppliedEvent, retreatRecordedDeletion,
                htarget, hitems] at hstep
          | some items =>
              have hshape := retreatDeletion_exact_update
                state.items items target item hfind hitems
              simp [retreatAppliedEvent, retreatRecordedDeletion,
                htarget, hitems] at hstep
              cases hstep
              exact ⟨target, item, rfl, hfind, hshape, rfl⟩

-- ============================================================
-- LC4. Reintroducing a recorded deletion increments its target's count
-- ============================================================

theorem advanceAppliedDeletion_count_rule
    (state after : MergeState)
    (id : EventId) (parents : List EventId) (index : Nat)
    (hstep : advanceAppliedEvent state
      { id := id, parents := parents, op := .delete index } = some after) :
    ∃ target : EventId, ∃ item : MergeItem,
      recordedDeletionTarget state id = some target ∧
      findMergeItem state.items target = some item ∧
      after.items = state.items.map (fun x =>
        if x.id == item.id then
          { item with prepareCount := item.prepareCount + 1 } else x) ∧
      after.deletions = state.deletions := by
  cases htarget : recordedDeletionTarget state id with
  | none =>
      simp [advanceAppliedEvent, advanceRecordedDeletion, htarget] at hstep
  | some target =>
      cases hfind : findMergeItem state.items target with
      | none =>
          simp [advanceAppliedEvent, advanceRecordedDeletion,
            advanceDeletion, htarget, hfind] at hstep
      | some item =>
          cases hitems : advanceDeletion state.items target with
          | none =>
              simp [advanceAppliedEvent, advanceRecordedDeletion,
                htarget, hitems] at hstep
          | some items =>
              have hshape := advanceDeletion_exact_update
                state.items items target item hfind hitems
              simp [advanceAppliedEvent, advanceRecordedDeletion,
                htarget, hitems] at hstep
              cases hstep
              exact ⟨target, item, rfl, hfind, hshape, rfl⟩

-- ============================================================
-- LC5. For a fixed version, neither transition changes expected counts
-- ============================================================

/-- The reference count formula depends only on the deletion table and the
    queried version. Retreat changes the actual counts, not the formula. -/
theorem retreatAppliedEvent_expected_count_fixed
    (state after : MergeState) (event : Event)
    (version : List EventId) (item : MergeItem)
    (hstep : retreatAppliedEvent state event = some after) :
    expectedPrepareCount after version item =
      expectedPrepareCount state version item := by
  apply expectedPrepareCount_same_records
    after state version item
  exact (retreatAppliedEvent_preserves_records
    state after event hstep)

/-- The analogous fact for advance. -/
theorem advanceAppliedEvent_expected_count_fixed
    (state after : MergeState) (event : Event)
    (version : List EventId) (item : MergeItem)
    (hstep : advanceAppliedEvent state event = some after) :
    expectedPrepareCount after version item =
      expectedPrepareCount state version item := by
  apply expectedPrepareCount_same_records
    after state version item
  exact (advanceAppliedEvent_preserves_records
    state after event hstep)

-- ============================================================
-- LC6. Effects, identities, and deletion records stay intact
-- ============================================================

/-- All three non-prepare parts are preserved by a successful retreat. -/
theorem retreatAppliedEvent_stable_bookkeeping
    (state after : MergeState) (event : Event)
    (hunique : UniqueMergeIds state.items)
    (hstep : retreatAppliedEvent state event = some after) :
    after.deletions = state.deletions ∧
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  have hrecords := retreatAppliedEvent_preserves_records
    state after event hstep
  have hcore := retreatAppliedEvent_correct_unique
    state after event hunique hstep
  exact ⟨hrecords, hcore.1, hcore.2⟩

/-- All three non-prepare parts are preserved by a successful advance. -/
theorem advanceAppliedEvent_stable_bookkeeping
    (state after : MergeState) (event : Event)
    (hunique : UniqueMergeIds state.items)
    (hstep : advanceAppliedEvent state event = some after) :
    after.deletions = state.deletions ∧
    effectText after.items = effectText state.items ∧
    UniqueMergeIds after.items := by
  have hrecords := advanceAppliedEvent_preserves_records
    state after event hstep
  have hcore := advanceAppliedEvent_correct_unique
    state after event hunique hstep
  exact ⟨hrecords, hcore.1, hcore.2⟩

-- ============================================================
-- LC7. A scheduled transition only selects membership-changing events
-- ============================================================

/-- Every scheduled retreat removes an event from the requested version. -/
theorem selected_retreat_has_membership_change
    (applied : EventGraph) (oldVersion newVersion : List EventId)
    (event : Event)
    (hselected : event ∈ eventsToRetreat applied oldVersion newVersion) :
    oldVersion.contains event.id = true ∧
    newVersion.contains event.id = false :=
  scheduledRetreat_count_membership applied oldVersion newVersion event hselected

/-- Every scheduled advance introduces an event into the requested version. -/
theorem selected_advance_has_membership_change
    (applied : EventGraph) (oldVersion newVersion : List EventId)
    (event : Event)
    (hselected : event ∈ eventsToAdvance applied oldVersion newVersion) :
    oldVersion.contains event.id = false ∧
    newVersion.contains event.id = true :=
  scheduledAdvance_count_membership applied oldVersion newVersion event hselected

/-!
# Version normalization and semantic equivalence

Decision D-08: causal versions have set-like membership semantics,
even though they are represented by lists.

This module proves that removing duplicate event IDs preserves:
* event membership,
* the meaning of a causal frontier,
* causal-closure properties,
* the membership of the executable causal-closure result,
* the version-indexed expected prepare counts.

We do not modify Executable.lean in this batch.
No sorry or new axioms are introduced.
-/

-- ============================================================
-- VM1. Define normalization
-- ============================================================

/-- Normalization never introduces a new ID. -/
theorem normalizeVersion_no_new_ids
    (version : List EventId) (id : EventId)
    (h : id ∈ normalizeVersion version) :
    id ∈ version :=
  (normalizeVersion_mem version id).mp h

/-- Normalization never loses an existing ID. -/
theorem normalizeVersion_no_lost_ids
    (version : List EventId) (id : EventId)
    (h : id ∈ version) :
    id ∈ normalizeVersion version :=
  (normalizeVersion_mem version id).mpr h

-- ============================================================
-- ============================================================
-- VM3. Connect logical membership with SameVersionMembers
-- ============================================================

/-- For event IDs, Boolean list containment corresponds
    to ordinary mathematical list membership. -/
private theorem version_contains_iff_mem
    (version : List EventId) (id : EventId) :
    version.contains id = true ↔ id ∈ version := by
  constructor
  · intro h
    obtain ⟨found, hfound, hbeq⟩ :=
      (List.contains_iff_exists_mem_beq).mp h
    have heq : id = found :=
      eventId_beq_implies_eq id found hbeq
    rw [heq]
    exact hfound
  · intro h
    apply (List.contains_iff_exists_mem_beq).mpr
    refine ⟨id, h, ?_⟩
    cases id with
    | mk replica seq =>
        change (replica == replica && seq == seq) = true
        simp

/-- Identical mathematical membership implies the existing
    Boolean-based SameVersionMembers specification. -/
theorem sameVersionMembers_of_mem_iff
    (v1 v2 : List EventId)
    (hmem : ∀ id, id ∈ v1 ↔ id ∈ v2) :
    SameVersionMembers v1 v2 := by
  intro id
  have h1 := version_contains_iff_mem v1 id
  have h2 := version_contains_iff_mem v2 id
  have hequiv := hmem id
  cases ha : v1.contains id with
  | false =>
      cases hb : v2.contains id with
      | false =>
          rfl
      | true =>
          have hv2 : id ∈ v2 := h2.mp hb
          have hv1 : id ∈ v1 := hequiv.mpr hv2
          have hc := h1.mpr hv1
          rw [ha] at hc
          cases hc
  | true =>
      cases hb : v2.contains id with
      | false =>
          have hv1 : id ∈ v1 := h1.mp ha
          have hv2 : id ∈ v2 := hequiv.mp hv1
          have hc := h2.mpr hv2
          rw [hb] at hc
          cases hc
      | true =>
          rfl

/-- Main semantic result: normalization preserves the
    existing notion of equivalent causal versions. -/
theorem normalizeVersion_same_members
    (version : List EventId) :
    SameVersionMembers version (normalizeVersion version) := by
  apply sameVersionMembers_of_mem_iff
  intro id
  exact (normalizeVersion_mem version id).symm

-- ============================================================
-- VM4. Preserve the graph-theoretic meaning of a frontier
-- ============================================================

/-- InVersion has precisely the same truth value after
    normalizing the frontier, even when its input contains
    repeated parent references. -/
theorem normalizeVersion_preserves_inVersion
    (graph : EventGraph)
    (frontier : Frontier)
    (id : EventId) :
    InVersion graph (normalizeVersion frontier) id ↔
      InVersion graph frontier id := by
  unfold InVersion
  constructor
  · intro h
    rcases h with hdirect | ⟨tip, htip, hbefore⟩
    · exact Or.inl ((normalizeVersion_mem frontier id).mp hdirect)
    · exact Or.inr
        ⟨tip, (normalizeVersion_mem frontier tip).mp htip, hbefore⟩
  · intro h
    rcases h with hdirect | ⟨tip, htip, hbefore⟩
    · exact Or.inl ((normalizeVersion_mem frontier id).mpr hdirect)
    · exact Or.inr
        ⟨tip, (normalizeVersion_mem frontier tip).mpr htip, hbefore⟩

/-- Normalization preserves causal closure.

    If every causal predecessor is represented before
    normalization, the same is true afterward. -/
theorem normalizeVersion_preserves_causal_closed
    (graph : EventGraph) (frontier : Frontier)
    (hclosed : CausallyClosed graph frontier) :
    CausallyClosed graph (normalizeVersion frontier) := by
  intro a b hb hab
  apply (normalizeVersion_preserves_inVersion
    graph frontier a).mpr
  apply hclosed a b
  · exact (normalizeVersion_preserves_inVersion
      graph frontier b).mp hb
  · exact hab

/-- Causal closure is equivalent in both directions,
    since normalization preserves frontier membership. -/
theorem normalizeVersion_causal_closed_iff
    (graph : EventGraph) (frontier : Frontier) :
    CausallyClosed graph (normalizeVersion frontier) ↔
      CausallyClosed graph frontier := by
  constructor
  · intro hclosed
    intro a b hb hab
    have hb' :=
      (normalizeVersion_preserves_inVersion
        graph frontier b).mpr hb
    have ha' := hclosed a b hb' hab
    exact (normalizeVersion_preserves_inVersion
      graph frontier a).mp ha'
  · exact normalizeVersion_preserves_causal_closed graph frontier

/-- The input graph's direct-parent closure property is also
    preserved by normalizing the list of allowed IDs. -/
theorem normalizeVersion_preserves_graph_closed
    (graph : EventGraph) (version : List EventId)
    (hclosed : GraphClosedIds graph version) :
    GraphClosedIds graph (normalizeVersion version) := by
  intro event hevent hid parent hparent
  apply (normalizeVersion_mem version parent).mpr
  apply hclosed event hevent
  · exact (normalizeVersion_mem version event.id).mp hid
  · exact hparent

-- ============================================================
-- VM5. Preserve the existing executable causal-closure meaning
-- ============================================================

/-- Normalization of the *current executable result* leaves
    its represented set of causal events unchanged.

    This theorem does not modify causalClosureIds. -/
theorem causalClosure_normalization_equiv
    (graph : EventGraph) (frontier : Frontier) :
    SameVersionMembers
      (causalClosureIds graph frontier)
      (normalizeVersion (causalClosureIds graph frontier)) := by
  exact normalizeVersion_same_members
    (causalClosureIds graph frontier)

/-- A normalized causal-closure result is duplicate-free
    even if the original frontier had repeated references. -/
theorem causalClosure_normalization_nodup
    (graph : EventGraph) (frontier : Frontier) :
    (normalizeVersion (causalClosureIds graph frontier)).Nodup := by
  exact normalizeVersion_nodup (causalClosureIds graph frontier)

/-- Version normalization preserves the expected prepare-count
    specification for every insertion record. -/
theorem expectedPrepareCount_normalizeVersion
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem) :
    expectedPrepareCount state version item =
      expectedPrepareCount state (normalizeVersion version) item := by
  exact expectedPrepareCount_same_version
    state version (normalizeVersion version) item
    (normalizeVersion_same_members version)

/-- A correct prepare state remains correct when its version
    representation is normalized. -/
theorem prepareStateMatches_normalizeVersion
    (state : MergeState)
    (version : List EventId)
    (hmatch : PrepareStateMatchesVersion state version) :
    PrepareStateMatchesVersion state (normalizeVersion version) := by
  exact prepareStateMatches_equivalent_version
    state version (normalizeVersion version)
    (normalizeVersion_same_members version) hmatch


/-!
# Version transition correctness

This module establishes event-selection properties of the
existing executable retreat/advance functions.

Retreat: old version membership AND NOT new membership.
Advance: new version membership AND NOT old membership.

These results describe which events are selected.
They do not yet prove the effects on prepare-state counts.
-/

-- ============================================================
-- VT1. Normalized causal versions have unique IDs
-- ============================================================

/-- Every computed causal version is duplicate-free. -/
theorem causalClosureIds_nodup
    (graph : EventGraph) (frontier : Frontier) :
    (causalClosureIds graph frontier).Nodup := by
  unfold causalClosureIds
  exact normalizeVersion_nodup _

-- ============================================================
-- VT2. Exact retreat-event selection
-- ============================================================

/-- An event is selected for retreat precisely when it was
    applied, is in the old version, and is not in the new one. -/
theorem mem_eventsToRetreat_iff
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    event ∈ eventsToRetreat applied oldVersion newVersion ↔
      event ∈ applied ∧
      (oldVersion.contains event.id &&
        !(newVersion.contains event.id)) = true :=
  eventsToRetreat_membership applied oldVersion newVersion event

/-- Retreat never selects an event outside applied history. -/
theorem retreat_event_was_applied
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (h : event ∈ eventsToRetreat
      applied oldVersion newVersion) :
    event ∈ applied :=
  retreat_schedule_event_applied applied oldVersion newVersion event h

-- ============================================================
-- VT3. Exact advance-event selection
-- ============================================================

/-- An event is selected for advance precisely when it was
    applied, is in the new version, and is not in the old one. -/
theorem mem_eventsToAdvance_iff
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    event ∈ eventsToAdvance applied oldVersion newVersion ↔
      event ∈ applied ∧
      (newVersion.contains event.id &&
        !(oldVersion.contains event.id)) = true :=
  eventsToAdvance_membership applied oldVersion newVersion event

/-- Advance never selects an event outside applied history. -/
theorem advance_event_was_applied
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event)
    (h : event ∈ eventsToAdvance
      applied oldVersion newVersion) :
    event ∈ applied :=
  advance_schedule_event_applied applied oldVersion newVersion event h

-- ============================================================
-- VT4. Retreat and advance are mutually exclusive
-- ============================================================

/-- No event can be selected for both retreat and advance
    in the same version transition. -/
theorem retreat_advance_selection_disjoint
    (applied : EventGraph)
    (oldVersion newVersion : List EventId)
    (event : Event) :
    ¬ (event ∈ eventsToRetreat
        applied oldVersion newVersion ∧
       event ∈ eventsToAdvance
        applied oldVersion newVersion) :=
  transition_schedules_disjoint applied oldVersion newVersion event


/-!
# Scheduled transition bridge

Normalizing causal version representations preserves the
executable retreat/advance schedule and the resulting
changePrepareVersion computation.

These statements concern version normalization.
The two local prepare-count laws remain to be proved.
-/

-- ============================================================
-- STB1. Normalizing versions preserves retreat selection
-- ============================================================

theorem eventsToRetreat_normalize_versions
    (applied : EventGraph)
    (oldVersion newVersion : List EventId) :
    eventsToRetreat applied oldVersion newVersion =
      eventsToRetreat applied
        (normalizeVersion oldVersion)
        (normalizeVersion newVersion) := by
  have hfilter :
      applied.filter (fun event =>
        oldVersion.contains event.id &&
          !(newVersion.contains event.id)) =
      applied.filter (fun event =>
        (normalizeVersion oldVersion).contains event.id &&
          !((normalizeVersion newVersion).contains event.id)) := by
    induction applied with
    | nil =>
        rfl
    | cons event rest ih =>
        have hold :=
          normalizeVersion_same_members oldVersion event.id
        have hnew :=
          normalizeVersion_same_members newVersion event.id
        simp only [List.filter_cons]
        rw [hold, hnew, ih]
  simp only [eventsToRetreat, hfilter]

-- ============================================================
-- STB2. Normalizing versions preserves advance selection
-- ============================================================

theorem eventsToAdvance_normalize_versions
    (applied : EventGraph)
    (oldVersion newVersion : List EventId) :
    eventsToAdvance applied oldVersion newVersion =
      eventsToAdvance applied
        (normalizeVersion oldVersion)
        (normalizeVersion newVersion) := by
  have hfilter :
      applied.filter (fun event =>
        newVersion.contains event.id &&
          !(oldVersion.contains event.id)) =
      applied.filter (fun event =>
        (normalizeVersion newVersion).contains event.id &&
          !((normalizeVersion oldVersion).contains event.id)) := by
    induction applied with
    | nil =>
        rfl
    | cons event rest ih =>
        have hold :=
          normalizeVersion_same_members oldVersion event.id
        have hnew :=
          normalizeVersion_same_members newVersion event.id
        simp only [List.filter_cons]
        rw [hold, hnew, ih]
  exact hfilter

-- ============================================================
-- STB3. Actual prepare transitions are normalization-invariant
-- ============================================================

/--
The executable prepare-state transition is unchanged by
normalizing the old and new causal version representations.

This is an equality of Option MergeState computations:
both versions either fail identically or produce the same
resulting merge state.
-/
theorem changePrepareVersion_normalize_versions
    (state : MergeState)
    (applied : EventGraph)
    (oldVersion newVersion : List EventId) :
    changePrepareVersion state applied oldVersion newVersion =
      changePrepareVersion state applied
        (normalizeVersion oldVersion)
        (normalizeVersion newVersion) := by
  unfold changePrepareVersion
  rw [eventsToRetreat_normalize_versions
    applied oldVersion newVersion]
  rw [eventsToAdvance_normalize_versions
    applied oldVersion newVersion]


/-!
# Reducing the remaining prepare-count obligations

This module connects our completed version-membership and
transition proofs to the two outstanding scheduled laws.

The results are reductions, not unconditional correctness
proofs. No new axioms or sorry statements are introduced.
-/

-- ============================================================
-- PCR1. Equivalent versions preserve the prepare invariant
-- ============================================================

/--
If the old and target versions have the same members,
the actual changePrepareVersion computation is a no-op.

Consequently, the prepare-state invariant is preserved
without any retreat/advance count-update assumptions.
-/
theorem scheduled_prepare_equivalent_case
    (graph before : EventGraph)
    (event : Event)
    (ctx : ReplayContext)
    (prepared : MergeState)
    (hmatch :
      PrepareStateMatchesVersion ctx.merge
        ctx.prepareVersion)
    (hsame :
      SameVersionMembers ctx.prepareVersion
        (parentVersionIds graph event))
    (hchange :
      changePrepareVersion ctx.merge before
        ctx.prepareVersion
        (parentVersionIds graph event) =
          some prepared) :
    PrepareStateMatchesVersion prepared
      (parentVersionIds graph event) := by
  have hnoop :=
    changePrepareVersion_equivalent_versions
      ctx.merge before ctx.prepareVersion
      (parentVersionIds graph event) hsame
  rw [hnoop] at hchange
  cases hchange
  exact prepareStateMatches_equivalent_version
    ctx.merge ctx.prepareVersion
    (parentVersionIds graph event) hsame hmatch

-- ============================================================
-- PCR2. Reduce ScheduledPrepareCountLaw to changed versions
-- ============================================================

/--
It suffices to prove the prepare-count law for scheduled
transitions whose old and target versions actually differ.

The equivalent-version case is proved unconditionally.
-/
theorem scheduledPrepareCountLaw_of_changed_cases
    (graph schedule : EventGraph)
    (hchanged :
      ∀ before after event
          (ctx : ReplayContext)
          (prepared : MergeState),
        schedule = before ++ event :: after →
        ctx.applied = before →
        PrepareStateMatchesVersion
          ctx.merge ctx.prepareVersion →
        ¬ SameVersionMembers
          ctx.prepareVersion
          (parentVersionIds graph event) →
        changePrepareVersion ctx.merge before
          ctx.prepareVersion
          (parentVersionIds graph event) =
            some prepared →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph event)) :
    ScheduledPrepareCountLaw graph schedule := by
  intro before after event ctx prepared
    hsplit happlied hmatch hchange
  by_cases hsame :
      SameVersionMembers ctx.prepareVersion
        (parentVersionIds graph event)
  · exact scheduled_prepare_equivalent_case
      graph before event ctx prepared
      hmatch hsame hchange
  · exact hchanged before after event ctx prepared
      hsplit happlied hmatch hsame hchange

-- ============================================================
-- PCR3. Separate insertion and deletion apply laws
-- ============================================================

/--
To establish ScheduledApplyCountLaw, we may prove
the local insertion and deletion cases independently.

Both branches must still be proved. This theorem only
performs the operation-case reduction.
-/
theorem scheduledApplyCountLaw_of_operation_cases
    (graph schedule : EventGraph)
    (hinsert :
      ∀ before after event
          (prepared merged : MergeState)
          (index : Nat) (value : Char),
        schedule = before ++ event :: after →
        event.op = EditOp.insert index value →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph event) →
        applyNewEvent prepared event = some merged →
        PrepareStateMatchesVersion merged
          (event.id :: parentVersionIds graph event))
    (hdelete :
      ∀ before after event
          (prepared merged : MergeState)
          (index : Nat),
        schedule = before ++ event :: after →
        event.op = EditOp.delete index →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph event) →
        applyNewEvent prepared event = some merged →
        PrepareStateMatchesVersion merged
          (event.id :: parentVersionIds graph event)) :
    ScheduledApplyCountLaw graph schedule := by
  intro before after event prepared merged
    hsplit hmatch happly
  cases hop : event.op with
  | insert index value =>
      exact hinsert before after event prepared merged
        index value hsplit hop hmatch happly
  | delete index =>
      exact hdelete before after event prepared merged
        index hsplit hop hmatch happly

end EgWalker
