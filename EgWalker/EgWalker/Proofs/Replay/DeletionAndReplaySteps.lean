import EgWalker.Proofs.Replay.IdentityTransport

/-!
# DeletionAndReplaySteps

Cohesive proofs grouped from the original modules. Individual theorem names
and signatures are unchanged. The consolidated sections retain their
original explanatory comments.
-/

namespace EgWalker

/-!
# Scheduled insertion from replay-context invariants

Previous scheduled insertion correctness required
insertion provenance and deletion-target validity
of the prepared state.

We now derive those two conditions from invariants
of the replay context's merge state.

The expected prepare-count condition remains explicit.
Its general proof for reachable states is a separate
correctness obligation.

No sorry declarations or new axioms.
-/

/--
Successful scheduled insertion preserves all three
invariants, assuming provenance and deletion-target
validity in the original replay context.

Unlike the previous theorem, the caller does not need
to separately establish these two properties after
prepareForEvent.
-/
theorem scheduledInsertion_from_context_invariants
    (graph schedule before after : EventGraph)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (ctx : ReplayContext)
    (prepared merged : MergeState)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++
        { id := id, parents := parents,
          op := .insert index value } :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hctxProv :
      InsertionItemProvenance ctx.applied ctx.merge)
    (hctxTargets :
      DeletionTargetsAllocated ctx.merge)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion
        { id := id, parents := parents,
          op := .insert index value } = some prepared)
    (hmatch :
      PrepareStateMatchesVersion prepared
        (parentVersionIds graph
          { id := id, parents := parents,
            op := .insert index value }))
    (happly :
      applyNewEvent prepared
        { id := id, parents := parents,
          op := .insert index value } = some merged) :
    InsertionItemProvenance
      (ctx.applied ++
        [{ id := id, parents := parents,
           op := .insert index value }]) merged ∧
    DeletionTargetsAllocated merged ∧
    PrepareStateMatchesVersion merged
      (id :: parentVersionIds graph
        { id := id, parents := parents,
          op := .insert index value }) := by

  have hprepared :
      InsertionItemProvenance ctx.applied prepared ∧
      DeletionTargetsAllocated prepared :=
    prepareForEvent_preserves_provenance_and_targets
      ctx.merge prepared graph ctx.applied
      ctx.prepareVersion
      { id := id, parents := parents,
        op := .insert index value }
      hctxProv hctxTargets hprepare

  exact scheduledInsertion_preserves_all_three
    graph schedule before after
    id parents index value ctx prepared merged
    hschedule hsplit hrun hprepare
    hprepared.2 hprepared.1 hmatch happly


/-!
# Lookup identity for deletion targets

A successful findMergeItem lookup returns an item
whose ID equals the ID being searched for.

This matters because deletion records store an
insertion ID rather than a character position.

No new axioms or sorry declarations.
-/

theorem deletion_lookup_returns_requested_id
    (items : MergeItems)
    (id : EventId)
    (item : MergeItem)
    (hfind : findMergeItem items id = some item) :
    item.id = id := by
  induction items with
  | nil =>
      simp [findMergeItem] at hfind
  | cons head tail ih =>
      by_cases h : (head.id == id) = true
      · have heq : head = item := by
          simpa [findMergeItem, List.find?, h]
            using hfind
        subst item
        exact eventId_beq_implies_eq head.id id h
      · have htail :
            findMergeItem tail id = some item := by
          simpa [findMergeItem, List.find?, h]
            using hfind
        exact ih htail

theorem resolved_deletion_has_requested_id
    (items : MergeItems)
    (deletionId : EventId)
    (index : Nat)
    (record : RecordedDeletion)
    (hresolve :
      resolveDeletion items deletionId index =
        some record) :
    record.deletionId = deletionId :=
  resolveDeletion_has_event_id items deletionId index record hresolve


/-!
# Successful executable deletion shape

A successful deletion:
* resolves an existing insertion target;
* replaces an existing item without changing its ID;
* prepends one deletion record;
* preserves every allocated insertion identity.

No new axioms or sorry declarations.
-/

theorem applyNewDeletion_execution_shape
    (before after : MergeState)
    (id : EventId)
    (index : Nat)
    (hrun :
      applyNewDeletion before id index = some after) :
    ∃ (record : RecordedDeletion)
      (item : MergeItem)
      (updated : MergeItems),
      record.deletionId = id ∧
      item.id = record.targetId ∧
      item ∈ before.items ∧
      replaceMergeItem before.items
        { item with
          prepareCount := item.prepareCount + 1,
          effectVisible := false } = some updated ∧
      after.items = updated ∧
      after.deletions =
        record :: before.deletions := by

  cases hduplicate :
      (recordedDeletionTarget before id).isSome with

  | true =>
      simp [applyNewDeletion, hduplicate] at hrun

  | false =>
      cases hresolve :
          resolveDeletion before.items id index with

      | none =>
          simp [applyNewDeletion, hduplicate, hresolve]
            at hrun

      | some record =>
          cases hfind :
              findMergeItem before.items record.targetId with

          | none =>
              simp [applyNewDeletion, hduplicate,
                hresolve, hfind] at hrun

          | some item =>
              cases hcount :
                  (item.prepareCount == 1) with

              | false =>
                  simp [applyNewDeletion, hduplicate,
                    hresolve, hfind] at hrun
                  have htrue :
                      (item.prepareCount == 1) = true := by
                    simp [hrun.1]
                  rw [hcount] at htrue
                  cases htrue

              | true =>
                  cases hreplace :
                      replaceMergeItem before.items
                        { item with
                          prepareCount :=
                            item.prepareCount + 1,
                          effectVisible := false } with

                  | none =>
                      simp [applyNewDeletion, hduplicate,
                        hresolve, hfind,
                        hreplace] at hrun

                  | some updated =>
                      simp [applyNewDeletion, hduplicate,
                        hresolve, hfind, hreplace] at hrun

                      have hout :
                          (some
                            { items := updated
                              deletions :=
                                record :: before.deletions }
                            : Option MergeState) =
                          some after := by
                        simpa [applyNewDeletion, hduplicate,
                          hresolve, hfind, hcount, hreplace]
                          using hrun.2

                      have hid :
                          record.deletionId = id :=
                        resolved_deletion_has_requested_id
                          before.items id index
                          record hresolve

                      have htarget :
                          item.id = record.targetId :=
                        deletion_lookup_returns_requested_id
                          before.items record.targetId
                          item hfind

                      have hmem :
                          item ∈ before.items :=
                        findMergeItem_returns_member
                          before.items record.targetId
                          item hfind

                      cases hout

                      exact ⟨record, item, updated,
                        hid, htarget, hmem,
                        hreplace, rfl, rfl⟩


/-!
# Deletion preserves target validity

An executable deletion adds a record targeting
an existing insertion item.

It replaces that insertion item without changing
the set of allocated insertion IDs.

No new axioms or sorry declarations.
-/

theorem applyNewDeletion_preserves_target_validity
    (before after : MergeState)
    (id : EventId)
    (index : Nat)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      applyNewDeletion before id index = some after) :
    DeletionTargetsAllocated after := by

  obtain ⟨record, item, updated,
    _, htarget, hmem,
    hreplace, hitems, hrecords⟩ :=
    applyNewDeletion_execution_shape
      before after id index hrun

  have hids :
      after.items.map MergeItem.id =
        before.items.map MergeItem.id := by
    rw [hitems]
    exact replaceMergeItem_preserves_ids
      before.items updated
      { item with
        prepareCount := item.prepareCount + 1,
        effectVisible := false }
      hreplace

  intro deletion hdeletion

  rw [hrecords] at hdeletion
  rcases List.mem_cons.mp hdeletion with
    hnew | hold

  · subst deletion
    obtain ⟨newItem, hnewMem, hnewId⟩ :=
      same_item_ids_find_new
        before.items after.items
        item hids hmem
    exact ⟨newItem, hnewMem,
      hnewId.trans htarget⟩

  · obtain ⟨oldItem, holdMem, holdId⟩ :=
      hvalid deletion hold

    obtain ⟨newItem, hnewMem, hnewId⟩ :=
      same_item_ids_find_new
        before.items after.items
        oldItem hids holdMem

    exact ⟨newItem, hnewMem,
      hnewId.trans holdId⟩


/-!
# Insertion provenance across deletion application

Applying a deletion does not allocate an insertion
item or change any existing insertion ID.

The new deletion event is appended to applied history,
but each insertion item's origin remains an earlier
insertion event.

No new axioms or sorry declarations.
-/

theorem applyNewDeletion_preserves_item_provenance
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      InsertionItemProvenance applied before)
    (hrun :
      applyNewDeletion before id index =
        some after) :
    InsertionItemProvenance
      (applied ++
        [{ id := id,
           parents := parents,
           op := .delete index }]) after := by

  obtain ⟨record, item, updated,
    _, _, _,
    hreplace, hitems, _⟩ :=
    applyNewDeletion_execution_shape
      before after id index hrun

  have hids :
      after.items.map MergeItem.id =
        before.items.map MergeItem.id := by
    rw [hitems]
    exact replaceMergeItem_preserves_ids
      before.items updated
      { item with
        prepareCount := item.prepareCount + 1,
        effectVisible := false }
      hreplace

  have hafter :
      InsertionItemProvenance applied after :=
    insertion_provenance_of_same_ids
      applied before after hprov hids

  intro allocated hallocated

  obtain ⟨origin, horigin, hid, hop⟩ :=
    hafter allocated hallocated

  refine ⟨origin, ?_, hid, hop⟩
  exact List.mem_append.mpr (Or.inl horigin)

theorem applyNewEvent_deletion_preserves_both
    (applied : EventGraph)
    (before after : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hrun :
      applyNewEvent before
        { id := id,
          parents := parents,
          op := .delete index } =
        some after) :
    InsertionItemProvenance
      (applied ++
        [{ id := id,
           parents := parents,
           op := .delete index }]) after ∧
    DeletionTargetsAllocated after := by

  have hdelete :
      applyNewDeletion before id index =
        some after := by
    simpa [applyNewEvent] using hrun

  constructor

  · exact
      applyNewDeletion_preserves_item_provenance
        applied before after
        id parents index hprov hdelete

  · exact
      applyNewDeletion_preserves_target_validity
        before after id index hvalid hdelete


/-!
# Prepared deletion invariant bridge

A successful preparation preserves insertion
provenance and deletion-target validity.

A subsequent successful deletion preserves those
properties when the deletion event is appended.

Thus both invariants survive the complete
prepare-and-apply deletion sequence.

No new axioms or sorry declarations.
-/

theorem preparedDeletion_preserves_invariants
    (graph applied : EventGraph)
    (before prepared after : MergeState)
    (version : List EventId)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      InsertionItemProvenance applied before)
    (hvalid :
      DeletionTargetsAllocated before)
    (hprepare :
      prepareForEvent before graph applied
        version
        { id := id,
          parents := parents,
          op := .delete index } =
        some prepared)
    (happly :
      applyNewEvent prepared
        { id := id,
          parents := parents,
          op := .delete index } =
        some after) :
    InsertionItemProvenance
      (applied ++
        [{ id := id,
           parents := parents,
           op := .delete index }]) after ∧
    DeletionTargetsAllocated after := by

  have hprepared :
      InsertionItemProvenance applied prepared ∧
      DeletionTargetsAllocated prepared :=
    prepareForEvent_preserves_provenance_and_targets
      before prepared graph applied version
      { id := id,
        parents := parents,
        op := .delete index }
      hprov hvalid hprepare

  exact applyNewEvent_deletion_preserves_both
    applied prepared after
    id parents index
    hprepared.1 hprepared.2 happly

theorem replayContextDeletion_preserves_invariants
    (graph : EventGraph)
    (ctx : ReplayContext)
    (prepared merged : MergeState)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      InsertionItemProvenance ctx.applied ctx.merge)
    (hvalid :
      DeletionTargetsAllocated ctx.merge)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion
        { id := id,
          parents := parents,
          op := .delete index } =
        some prepared)
    (happly :
      applyNewEvent prepared
        { id := id,
          parents := parents,
          op := .delete index } =
        some merged) :
    InsertionItemProvenance
      (ctx.applied ++
        [{ id := id,
           parents := parents,
           op := .delete index }]) merged ∧
    DeletionTargetsAllocated merged := by

  exact preparedDeletion_preserves_invariants
    graph ctx.applied ctx.merge prepared merged
    ctx.prepareVersion id parents index
    hprov hvalid hprepare happly


/-!
# Decompose one successful replay step

Every successful replayOneEvent execution consists of:
1. successful preparation;
2. successful application;
3. an updated replay context.

No sorry declarations or new axioms.
-/

theorem replayOneEvent_execution_shape
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hrun :
      replayOneEvent graph ctx next = some result) :
    ∃ prepared merged,
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared ∧
      applyNewEvent prepared next = some merged ∧
      result.merge = merged ∧
      result.applied = ctx.applied ++ [next] ∧
      result.prepareVersion =
        next.id :: parentVersionIds graph next := by

  cases hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next with

  | none =>
      simp [replayOneEvent, hprepare] at hrun

  | some prepared =>
      cases happly : applyNewEvent prepared next with

      | none =>
          simp [replayOneEvent, hprepare, happly]
            at hrun

      | some merged =>
          have hout :
              ({ merge := merged
                 applied := ctx.applied ++ [next]
                 prepareVersion :=
                   next.id :: parentVersionIds graph next }
                : ReplayContext) = result := by
            simpa [replayOneEvent, hprepare, happly]
              using hrun

          cases hout

          exact ⟨prepared, merged,
            rfl, happly, rfl, rfl, rfl⟩


/-!
# Invariants after one successful deletion replay

Unlike the insertion case, preservation of insertion
provenance and deletion-target validity requires no
additional count-correctness premise.

No sorry declarations or new axioms.
-/

theorem replayOneDeletion_preserves_invariants
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (hprov :
      InsertionItemProvenance ctx.applied ctx.merge)
    (hvalid :
      DeletionTargetsAllocated ctx.merge)
    (hrun :
      replayOneEvent graph ctx
        { id := id, parents := parents,
          op := .delete index } = some result) :
    InsertionItemProvenance result.applied result.merge ∧
    DeletionTargetsAllocated result.merge := by

  obtain ⟨prepared, merged,
    hprepare, happly, hmerge, happlied, _⟩ :=
    replayOneEvent_execution_shape
      graph ctx result
      { id := id, parents := parents,
        op := .delete index } hrun

  have hpreserved :=
    preparedDeletion_preserves_invariants
      graph ctx.applied ctx.merge prepared merged
      ctx.prepareVersion id parents index
      hprov hvalid hprepare happly

  simpa [hmerge, happlied] using hpreserved


/-!
# Invariants after one successful insertion replay

Starting from valid context invariants, preparation
preserves insertion provenance and target validity.

Freshness excludes deletion records targeting the
new event ID.

The prepare-count invariant and deletion-ID freshness
remain explicit assumptions.

No sorry declarations or new axioms.
-/

theorem replayOneInsertion_preserves_invariants
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (id : EventId)
    (parents : List EventId)
    (index : Nat)
    (value : Char)
    (hprov :
      InsertionItemProvenance ctx.applied ctx.merge)
    (hvalid :
      DeletionTargetsAllocated ctx.merge)
    (hfresh :
      ∀ prior, prior ∈ ctx.applied →
        prior.id ≠ id)
    (hcountReady :
      ∀ prepared,
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion
          { id := id, parents := parents,
            op := .insert index value } =
          some prepared →
        PrepareStateMatchesVersion prepared
          (parentVersionIds graph
            { id := id, parents := parents,
              op := .insert index value }))
    (hdeletionFresh :
      ∀ prepared,
        prepareForEvent ctx.merge graph ctx.applied
          ctx.prepareVersion
          { id := id, parents := parents,
            op := .insert index value } =
          some prepared →
        ∀ record, record ∈ prepared.deletions →
          record.deletionId ≠ id)
    (hrun :
      replayOneEvent graph ctx
        { id := id, parents := parents,
          op := .insert index value } = some result) :
    InsertionItemProvenance result.applied result.merge ∧
    DeletionTargetsAllocated result.merge ∧
    PrepareStateMatchesVersion result.merge
      (id :: parentVersionIds graph
        { id := id, parents := parents,
          op := .insert index value }) := by

  let next : Event :=
    { id := id, parents := parents,
      op := .insert index value }

  obtain ⟨prepared, merged,
    hprepare, happly, hmerge, happlied, _⟩ :=
    replayOneEvent_execution_shape
      graph ctx result next hrun

  have hprepared :
      InsertionItemProvenance ctx.applied prepared ∧
      DeletionTargetsAllocated prepared :=
    prepareForEvent_preserves_provenance_and_targets
      ctx.merge prepared graph ctx.applied
      ctx.prepareVersion next
      hprov hvalid hprepare

  have hnoTarget :
      ∀ record, record ∈ prepared.deletions →
        record.targetId ≠ id := by
    have hnextFresh :
        ∀ prior, prior ∈ ctx.applied →
          prior.id ≠ next.id := hfresh
    exact valid_deletion_targets_exclude_fresh_id
      ctx.applied prepared next
      hprepared.2 hprepared.1 hnextFresh

  have hstep :=
    applyNewEvent_insertion_preserves_invariants
      ctx.applied prepared merged
      (parentVersionIds graph next)
      id parents index value
      hprepared.1
      (hcountReady prepared hprepare)
      hfresh
      (hdeletionFresh prepared hprepare)
      hnoTarget happly

  have htargetResult :
      DeletionTargetsAllocated merged :=
    applyNewEvent_insertion_preserves_targets
      prepared merged id parents index value
      hprepared.2 happly

  have hfinal :
      InsertionItemProvenance result.applied result.merge ∧
      DeletionTargetsAllocated result.merge ∧
      PrepareStateMatchesVersion result.merge
        (id :: parentVersionIds graph next) := by
    rw [hmerge, happlied]
    exact ⟨hstep.1, htargetResult, hstep.2⟩

  exact hfinal


/-!
# Combined replay-context invariant

This packages insertion provenance and deletion-target
validity for a replay context.

The insertion readiness predicate records the extra
facts required for the insertion branch.

It is an explicit proof obligation, not an axiom.

No sorry declarations or new axioms.
-/

def ReplayContextHasOrigins
    (ctx : ReplayContext) : Prop :=
  InsertionItemProvenance ctx.applied ctx.merge ∧
  DeletionTargetsAllocated ctx.merge

def ReplayInsertionReady
    (graph : EventGraph)
    (ctx : ReplayContext)
    (next : Event) : Prop :=
  ∀ (index : Nat) (value : Char)
    (prepared : MergeState),
    next.op = .insert index value →
    prepareForEvent ctx.merge graph ctx.applied
      ctx.prepareVersion next = some prepared →
    (∀ prior, prior ∈ ctx.applied →
      prior.id ≠ next.id) ∧
    PrepareStateMatchesVersion prepared
      (parentVersionIds graph next) ∧
    (∀ record, record ∈ prepared.deletions →
      record.deletionId ≠ next.id)

theorem emptyReplayContext_has_origins :
    ReplayContextHasOrigins emptyReplayContext := by
  constructor
  · exact empty_insertion_item_provenance
  · exact empty_deletion_targets_allocated

theorem replayOneEvent_preserves_origins_if_ready
    (graph : EventGraph)
    (ctx result : ReplayContext)
    (next : Event)
    (hvalid : ReplayContextHasOrigins ctx)
    (hready : ReplayInsertionReady graph ctx next)
    (hrun :
      replayOneEvent graph ctx next = some result) :
    ReplayContextHasOrigins result := by

  cases next with
  | mk id parents op =>
      cases op with

      | delete index =>
          exact replayOneDeletion_preserves_invariants
            graph ctx result id parents index
            hvalid.1 hvalid.2 hrun

      | insert index value =>
          obtain ⟨prepared, merged,
            hprepare, _, _, _, _⟩ :=
            replayOneEvent_execution_shape
              graph ctx result
              { id := id, parents := parents,
                op := .insert index value } hrun

          have hrequirements :=
            hready index value prepared rfl hprepare

          have hcountReady :
              ∀ state,
                prepareForEvent ctx.merge graph ctx.applied
                  ctx.prepareVersion
                  { id := id, parents := parents,
                    op := .insert index value } =
                  some state →
                PrepareStateMatchesVersion state
                  (parentVersionIds graph
                    { id := id, parents := parents,
                      op := .insert index value }) := by
            intro state hstate
            have heq : state = prepared := by
              rw [hprepare] at hstate
              cases hstate
              rfl
            subst state
            exact hrequirements.2.1

          have hdeletionReady :
              ∀ state,
                prepareForEvent ctx.merge graph ctx.applied
                  ctx.prepareVersion
                  { id := id, parents := parents,
                    op := .insert index value } =
                  some state →
                ∀ record, record ∈ state.deletions →
                  record.deletionId ≠ id := by
            intro state hstate
            have heq : state = prepared := by
              rw [hprepare] at hstate
              cases hstate
              rfl
            subst state
            exact hrequirements.2.2

          have hresult :=
            replayOneInsertion_preserves_invariants
              graph ctx result
              id parents index value
              hvalid.1 hvalid.2
              hrequirements.1
              hcountReady hdeletionReady hrun

          exact ⟨hresult.1, hresult.2.1⟩

end EgWalker
