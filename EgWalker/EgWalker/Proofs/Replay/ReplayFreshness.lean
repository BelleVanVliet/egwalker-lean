import EgWalker.Proofs.Causal.ReplayPrefix
import EgWalker.Proofs.Replay.DeletionProvenance

/-!
# Fresh event identifiers in actual scheduled replay

The scheduler guarantees that the next event's ID is
different from every earlier scheduled event ID.

We connect that guarantee to the applied-history field
of a successfully reached executable replay context.

No new axioms or sorry declarations.
-/

namespace EgWalker

-- ============================================================
-- RF1. The next scheduled ID is fresh in the actual context
-- ============================================================

/--
After successfully replaying a scheduled prefix, the next
event has an ID different from every event in ctx.applied.

This combines scheduler freshness with the executable
replay-prefix bookkeeping invariant.
-/
theorem scheduledReplay_next_fresh
    (graph schedule before after : EventGraph)
    (event : Event)
    (ctx : ReplayContext)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx) :
    ∀ prior,
      prior ∈ ctx.applied →
      prior.id ≠ event.id := by

  have hshape :
      ReplayPrefixShape graph before ctx :=
    replayFold_prefix_shape graph before ctx hrun

  have happlied :
      ctx.applied = before :=
    hshape.1

  have hfresh :=
    topologicalEvents_fresh_at_prefix
      graph schedule before after event
      hschedule hsplit

  intro prior hprior

  have hbefore : prior ∈ before := by
    simpa [happlied] using hprior

  exact hfresh prior hbefore

-- ============================================================
-- RF2. Freshness also follows from a complete successful run
-- ============================================================

/--
In any complete successful scheduled replay, we can
recover the context immediately before an event and
prove the event ID is fresh in its applied history.
-/
theorem scheduledReplay_prefix_fresh_exists
    (graph schedule before after : EventGraph)
    (event : Event)
    (finish : ReplayContext)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after)
    (hrun :
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some finish) :
    ∃ ctx : ReplayContext,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      (∀ prior,
        prior ∈ ctx.applied →
        prior.id ≠ event.id) := by

  have hfull :
      (before ++ event :: after).foldlM
        (replayOneEvent graph)
        emptyReplayContext = some finish := by
    rw [← hsplit]
    exact hrun

  obtain ⟨ctx, hbefore, _⟩ :=
    replayFold_split_success
      graph before (event :: after)
      emptyReplayContext finish hfull

  refine ⟨ctx, hbefore, ?_⟩

  exact scheduledReplay_next_fresh
    graph schedule before after event ctx
    hschedule hsplit hbefore


/-!
## Excluding future event IDs from stored deletion records

We combine two established facts:

1. A successful replay prefix has valid deletion provenance.
2. The next scheduled event ID is fresh in applied history.

Consequently, no existing deletion record can already
claim the next event's ID.

This rules out the ID collision in our insertion
counterexample for reachable scheduled replay contexts.

The full insertion prepare-count law remains outstanding.

No new axioms or sorry declarations.
-/

-- ============================================================
-- IF1. Actual replay excludes future deletion-record IDs
-- ============================================================

/--
A successfully reached scheduled replay context cannot
contain a deletion record whose deletionId equals the
next scheduled event's ID.

This is the direct combination of replay provenance
and scheduled event-ID freshness.
-/
theorem scheduledReplay_no_future_deletion_id
    (graph schedule before after : EventGraph)
    (event : Event)
    (ctx : ReplayContext)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx) :
    ∀ record,
      record ∈ ctx.merge.deletions →
      record.deletionId ≠ event.id := by

  have hprovenance :
      DeletionRecordProvenance
        ctx.applied ctx.merge :=
    replayFold_deletion_provenance
      graph before ctx hrun

  have hfresh :
      ∀ prior,
        prior ∈ ctx.applied →
        prior.id ≠ event.id :=
    scheduledReplay_next_fresh
      graph schedule before after event ctx
      hschedule hsplit hrun

  exact provenance_excludes_fresh_id
    ctx.applied ctx.merge event
    hprovenance hfresh

-- ============================================================
-- IF2. Exclude the collision at every successful position
-- ============================================================

/--
For any position in a fully successful scheduled replay,
there exists an actual intermediate context in which
no stored deletion record uses the next event's ID.

The theorem is about executable replay, not an arbitrary
MergeState or an opaque reference implementation.
-/
theorem scheduledReplay_no_future_deletion_id_at_position
    (graph schedule before after : EventGraph)
    (event : Event)
    (finish : ReplayContext)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ event :: after)
    (hrun :
      schedule.foldlM (replayOneEvent graph)
        emptyReplayContext = some finish) :
    ∃ ctx : ReplayContext,
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx ∧
      (∀ record,
        record ∈ ctx.merge.deletions →
        record.deletionId ≠ event.id) := by

  have hfull :
      (before ++ event :: after).foldlM
        (replayOneEvent graph)
        emptyReplayContext = some finish := by
    rw [← hsplit]
    exact hrun

  obtain ⟨ctx, hbefore, _⟩ :=
    replayFold_split_success
      graph before (event :: after)
      emptyReplayContext finish hfull

  refine ⟨ctx, hbefore, ?_⟩

  exact scheduledReplay_no_future_deletion_id
    graph schedule before after event ctx
    hschedule hsplit hbefore


/-!
## Freshness survives executable prepare transitions

A successfully replayed scheduled prefix has valid
deletion provenance and a fresh next-event ID.

Moving the merge state to the next event's causal
parent version preserves the deletion records'
provenance and therefore excludes records carrying
the next event's ID.

No new axioms or sorry.
-/

/--
After the actual prepare transition succeeds, no stored
deletion record has the identity of the next scheduled
event.
-/
theorem scheduledPrepared_no_future_deletion_id
    (graph schedule before after : EventGraph)
    (next : Event)
    (ctx : ReplayContext)
    (prepared : MergeState)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ next :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared) :
    ∀ record,
      record ∈ prepared.deletions →
      record.deletionId ≠ next.id := by
  have hprov :
      DeletionRecordProvenance
        ctx.applied ctx.merge :=
    replayFold_deletion_provenance
      graph before ctx hrun

  have hprepared :
      DeletionRecordProvenance
        ctx.applied prepared :=
    provenance_prepareForEvent
      graph ctx.applied ctx.merge prepared
      ctx.prepareVersion next
      hprov hprepare

  have hfresh :
      ∀ prior,
        prior ∈ ctx.applied →
        prior.id ≠ next.id :=
    scheduledReplay_next_fresh
      graph schedule before after next ctx
      hschedule hsplit hrun

  exact provenance_excludes_fresh_id
    ctx.applied prepared next hprepared hfresh

/--
The freshness guarantee holds independently of whether
the next event is an insertion or deletion.
-/
theorem scheduledPrepared_no_future_deletion_id_for_insert
    (graph schedule before after : EventGraph)
    (next : Event)
    (ctx : ReplayContext)
    (prepared : MergeState)
    (index : Nat)
    (value : Char)
    (hop : next.op = .insert index value)
    (hschedule :
      topologicalEvents graph = some schedule)
    (hsplit :
      schedule = before ++ next :: after)
    (hrun :
      before.foldlM (replayOneEvent graph)
        emptyReplayContext = some ctx)
    (hprepare :
      prepareForEvent ctx.merge graph ctx.applied
        ctx.prepareVersion next = some prepared) :
    ∀ record,
      record ∈ prepared.deletions →
      record.deletionId ≠ next.id := by
  exact scheduledPrepared_no_future_deletion_id
    graph schedule before after next ctx prepared
    hschedule hsplit hrun hprepare

end EgWalker
