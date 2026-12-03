import EgWalker.Proofs.Replay.ReplayHistory

/-!
# CountBaseline

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Initial prepare-count invariant

The empty replay context starts with:
* no allocated insertion items;
* no recorded deletions;
* an empty prepare version.

Its prepare counts are therefore correct.

No new axioms or sorry declarations.
-/

theorem emptyReplayContext_matches_prepare_version :
    PrepareStateMatchesVersion
      emptyReplayContext.merge
      emptyReplayContext.prepareVersion := by
  exact empty_prepare_state_matches_version

theorem emptyReplayContext_matches_all_invariants :
    ReplayContextHasFullHistory emptyReplayContext ∧
    PrepareStateMatchesVersion
      emptyReplayContext.merge
      emptyReplayContext.prepareVersion := by
  exact ⟨emptyReplayContext_has_full_history,
    emptyReplayContext_matches_prepare_version⟩

/--
For a valid prepare state, every allocated insertion
outside the represented version has prepare count zero.
-/
theorem count_invariant_absent_item_zero
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (habsent :
      version.contains item.id = false) :
    item.prepareCount = 0 :=
  absent_insertion_has_zero_prepare_count state version item hmatch hmem habsent

/--
Every allocated insertion included in the represented
version has a strictly positive prepare count.
-/
theorem count_invariant_present_item_positive
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hpresent :
      version.contains item.id = true) :
    0 < item.prepareCount :=
  matched_present_insertion_positive state version item hmatch hmem hpresent


/-!
# Count correctness when preparation is already aligned

If the next event's parent version equals the current
prepare version, preparation performs no retreat
or advance operations.

Consequently the state and its count invariant are
unchanged.

No new axioms or sorry declarations.
-/

theorem unchanged_prepare_preserves_count_invariant
    (graph applied : EventGraph)
    (state prepared : MergeState)
    (version : List EventId)
    (next : Event)
    (hmatch :
      PrepareStateMatchesVersion state version)
    (hsame :
      parentVersionIds graph next = version)
    (havailable :
      (parentVersionIds graph next).all
        (fun id =>
          applied.any (fun event => event.id == id)) =
        true)
    (hprepare :
      prepareForEvent state graph applied
        version next = some prepared) :
    PrepareStateMatchesVersion prepared
      (parentVersionIds graph next) := by

  have hunchanged :
      prepareForEvent state graph applied
        version next = some state :=
    prepareForEvent_same_version
      state graph applied version next
      hsame havailable

  rw [hunchanged] at hprepare
  cases hprepare
  rw [hsame]
  exact hmatch

theorem unchanged_prepare_preserves_state
    (graph applied : EventGraph)
    (state prepared : MergeState)
    (version : List EventId)
    (next : Event)
    (hsame :
      parentVersionIds graph next = version)
    (havailable :
      (parentVersionIds graph next).all
        (fun id =>
          applied.any (fun event => event.id == id)) =
        true)
    (hprepare :
      prepareForEvent state graph applied
        version next = some prepared) :
    prepared = state := by

  have hunchanged :=
    prepareForEvent_same_version
      state graph applied version next
      hsame havailable

  rw [hunchanged] at hprepare
  cases hprepare
  rfl


/-!
# Insertion count readiness for unchanged preparation

When the requested parent version already equals
the replay context's prepare version, the existing
count invariant establishes count readiness.

No new axioms or sorry declarations.
-/

theorem sameVersion_insertion_count_ready
    (graph : EventGraph)
    (ctx : ReplayContext)
    (next : Event)
    (hmatch :
      PrepareStateMatchesVersion
        ctx.merge ctx.prepareVersion)
    (hsame :
      parentVersionIds graph next =
        ctx.prepareVersion)
    (havailable :
      (parentVersionIds graph next).all
        (fun id =>
          ctx.applied.any
            (fun event => event.id == id)) =
        true) :
    ∀ (index : Nat) (value : Char)
      (prepared : MergeState),
      next.op = .insert index value →
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next =
          some prepared →
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph next) := by

  intro index value prepared _ hprepare

  exact unchanged_prepare_preserves_count_invariant
    graph ctx.applied ctx.merge prepared
    ctx.prepareVersion next
    hmatch hsame havailable hprepare

/--
Combined with deletion-ID history and fresh event IDs,
unchanged-version count correctness is sufficient for
the complete insertion-readiness predicate.
-/
theorem sameVersion_replayInsertionReady
    (graph : EventGraph)
    (ctx : ReplayContext)
    (next : Event)
    (hhistory :
      DeletionIdsInHistory ctx.applied ctx.merge)
    (hmatch :
      PrepareStateMatchesVersion
        ctx.merge ctx.prepareVersion)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ next.id)
    (hsame :
      parentVersionIds graph next =
        ctx.prepareVersion)
    (havailable :
      (parentVersionIds graph next).all
        (fun id =>
          ctx.applied.any
            (fun event => event.id == id)) =
        true) :
    ReplayInsertionReady graph ctx next := by

  apply replayInsertionReady_from_history_and_counts
    graph ctx next hhistory hfresh

  exact sameVersion_insertion_count_ready
    graph ctx next hmatch hsame havailable


/-!
# Executable replay invariant for aligned preparation

This removes the insertion-readiness assumption
from the same-version case.

Instead, insertion readiness is derived from:
* current count correctness;
* deletion-ID history;
* event-ID freshness;
* matching parent and prepare versions.

No new axioms or sorry declarations.
-/

theorem replaySameVersion_preserves_origins
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hvalid :
      ReplayContextHasFullHistory ctx)
    (hmatch :
      PrepareStateMatchesVersion
        ctx.merge ctx.prepareVersion)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ next.id)
    (hsame :
      parentVersionIds graph next =
        ctx.prepareVersion)
    (havailable :
      (parentVersionIds graph next).all
        (fun id =>
          ctx.applied.any
            (fun event => event.id == id)) =
        true)
    (hrun :
      replayOneEvent graph ctx next =
        some result) :
    ReplayContextHasFullHistory result := by

  have hready :
      ReplayInsertionReady graph ctx next :=
    sameVersion_replayInsertionReady
      graph ctx next
      hvalid.2 hmatch
      hfresh hsame havailable

  exact replayOneEvent_preserves_full_history_if_ready
    graph ctx result next hvalid hready hrun

/--
For an aligned insertion, the count invariant also
holds in the resulting replay context.

Unlike the theorem above, this is insertion-specific
because deletion-count preservation still needs its
own executable proof.
-/
theorem replaySameVersion_insertion_counts
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hvalid :
      ReplayContextHasFullHistory ctx)
    (hmatch :
      PrepareStateMatchesVersion
        ctx.merge ctx.prepareVersion)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ id)
    (hsame :
      parentVersionIds graph
        { id := id, parents := parents,
          op := .insert index value } =
        ctx.prepareVersion)
    (havailable :
      (parentVersionIds graph
        { id := id, parents := parents,
          op := .insert index value }).all
        (fun id =>
          ctx.applied.any
            (fun event => event.id == id)) =
        true)
    (hrun :
      replayOneEvent graph ctx
        { id := id, parents := parents,
          op := .insert index value } =
        some result) :
    PrepareStateMatchesVersion
      result.merge result.prepareVersion := by

  let next : Event :=
    { id := id, parents := parents,
      op := .insert index value }

  have hready :
      ReplayInsertionReady graph ctx next :=
    sameVersion_replayInsertionReady
      graph ctx next
      hvalid.2 hmatch
      hfresh hsame havailable

  obtain ⟨prepared, merged,
    hprepare, _, hmerge, _, hversion⟩ :=
    replayOneEvent_execution_shape
      graph ctx result next hrun

  have hrequirements :
      (∀ prior, prior ∈ ctx.applied →
        prior.id ≠ next.id) ∧
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph next) ∧
      (∀ record, record ∈ prepared.deletions →
        record.deletionId ≠ next.id) :=
    hready index value prepared rfl hprepare

  have hcountReady :
      ∀ state,
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion next = some state →
        PrepareStateMatchesVersion state
          (parentVersionIds graph next) := by
    intro state hstate
    exact unchanged_prepare_preserves_count_invariant
      graph ctx.applied ctx.merge state
      ctx.prepareVersion next
      hmatch hsame havailable hstate

  have hdeletionReady :
      ∀ state,
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion next = some state →
        ∀ record, record ∈ state.deletions →
          record.deletionId ≠ id := by
    intro state hstate
    exact prepared_deletion_ids_exclude_fresh
      graph ctx.applied ctx.merge state
      ctx.prepareVersion next
      hvalid.2 hfresh hstate

  have hinsertion :=
    replayOneInsertion_preserves_invariants
      graph ctx result id parents index value
      hvalid.1.1 hvalid.1.2
      hfresh hcountReady hdeletionReady hrun

  rw [hversion]
  exact hinsertion.2.2


/-!
# Combined invariants for changed-version preparation

This connects the existing general prepare-count
reconstruction theorem with our newly proved
provenance and deletion-history preservation results.

Three count-reconstruction obligations remain:
* correctness of individual retreat steps;
* correctness of individual advance steps;
* membership-equivalence of the computed schedule.

These hypotheses are explicit and are NOT axioms.

No sorry declarations or new axioms.
-/

theorem changedVersion_prepare_combined_invariants
    (graph : EventGraph)
    (ctx : ReplayContext)
    (next : Event)
    (prepared : MergeState)
    (hvalid :
      ReplayContextHasFullHistory ctx)
    (hmatch :
      PrepareStateMatchesVersion
        ctx.merge ctx.prepareVersion)
    (hretreat :
      ∀ (s t : MergeState) (event : Event)
        (version : List EventId),
        PrepareStateMatchesVersion s version →
        retreatAppliedEvent s event = some t →
        PrepareStateMatchesVersion t
          (retreatVersionStep version event))
    (hadvance :
      ∀ (s t : MergeState) (event : Event)
        (version : List EventId),
        PrepareStateMatchesVersion s version →
        advanceAppliedEvent s event = some t →
        PrepareStateMatchesVersion t
          (advanceVersionStep version event))
    (hschedule :
      SameVersionMembers
        ((eventsToAdvance ctx.applied
            ctx.prepareVersion
            (parentVersionIds graph next)).foldl
          advanceVersionStep
          ((eventsToRetreat ctx.applied
              ctx.prepareVersion
              (parentVersionIds graph next)).foldl
            retreatVersionStep ctx.prepareVersion))
        (parentVersionIds graph next))
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next =
        some prepared) :
    PrepareStateMatchesVersion prepared
      (parentVersionIds graph next) ∧
    InsertionItemProvenance ctx.applied prepared ∧
    DeletionTargetsAllocated prepared ∧
    DeletionIdsInHistory ctx.applied prepared := by

  have hcounts :
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph next) :=
    prepareForEvent_matches_parents
      ctx.merge prepared graph ctx.applied
      ctx.prepareVersion next
      hmatch hretreat hadvance hschedule hprepare

  have horigins :
      InsertionItemProvenance ctx.applied prepared ∧
      DeletionTargetsAllocated prepared :=
    prepareForEvent_preserves_provenance_and_targets
      ctx.merge prepared graph ctx.applied
      ctx.prepareVersion next
      hvalid.1.1 hvalid.1.2 hprepare

  have hhistory :
      DeletionIdsInHistory ctx.applied prepared :=
    prepareForEvent_preserves_deletion_history
      graph ctx.applied ctx.merge prepared
      ctx.prepareVersion next
      hvalid.2 hprepare

  exact ⟨hcounts, horigins.1, horigins.2, hhistory⟩

end EgWalker
