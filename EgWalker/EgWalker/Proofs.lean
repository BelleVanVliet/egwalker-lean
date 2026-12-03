-- Generic List, EventId and event-graph lemmas
import EgWalker.Proofs.Basic.ListLemmas
import EgWalker.Proofs.Basic.EventIdLemmas
import EgWalker.Proofs.Basic.EventGraphLemmas

-- Generic lockstep simulation of partial folds (no Eg-walker content)
import EgWalker.Proofs.Simulation.Lockstep
import EgWalker.Proofs.Simulation.ReplayFolds

-- Causal closure, topological schedules, schedule prefixes
import EgWalker.Proofs.Causal.ClosureSaturation
import EgWalker.Proofs.Causal.ReplayWitness
import EgWalker.Proofs.Causal.SchedulerSoundness
import EgWalker.Proofs.Causal.SchedulerProgress
import EgWalker.Proofs.Causal.SchedulerValidity
import EgWalker.Proofs.Causal.Scheduling
import EgWalker.Proofs.Causal.PrepareAvailability
import EgWalker.Proofs.Causal.ReplayPrefix
import EgWalker.Proofs.Causal.PrepareCountLaws
import EgWalker.Proofs.Causal.TopoOrder
import EgWalker.Proofs.Causal.SchedulePrefix

-- Invariants of the executable replay: records, counts, deletions
import EgWalker.Proofs.Replay.CausalAndDeletion
import EgWalker.Proofs.Replay.RecordedDeletionLog
import EgWalker.Proofs.Replay.EffectAndIdentity
import EgWalker.Proofs.Replay.VersionsAndCounts
import EgWalker.Proofs.Replay.EffectPreservation
import EgWalker.Proofs.Replay.PrepareReconstruction
import EgWalker.Proofs.Replay.CountPreconditions
import EgWalker.Proofs.Replay.CausalSchedules
import EgWalker.Proofs.Replay.ReplayIdentity
import EgWalker.Proofs.Replay.ExactTransitions
import EgWalker.Proofs.Replay.CombinedInvariants
import EgWalker.Proofs.Replay.RecordAndReplayInvariants
import EgWalker.Proofs.Replay.DeletionProvenance
import EgWalker.Proofs.Replay.VersionTransitionLaws
import EgWalker.Proofs.Replay.ReplayFreshness
import EgWalker.Proofs.Replay.InsertionCounts
import EgWalker.Proofs.Replay.InsertionProvenance
import EgWalker.Proofs.Replay.InsertionInvariants
import EgWalker.Proofs.Replay.TargetValidity
import EgWalker.Proofs.Replay.IdentityTransport
import EgWalker.Proofs.Replay.DeletionAndReplaySteps
import EgWalker.Proofs.Replay.ReplayHistory
import EgWalker.Proofs.Replay.CountBaseline
import EgWalker.Proofs.Replay.CountTransitionLaws
import EgWalker.Proofs.Replay.CountArithmetic
import EgWalker.Proofs.Replay.ScopedCountInvariants
import EgWalker.Proofs.Replay.RecordedDeletionTransitions
import EgWalker.Proofs.Replay.AppliedTransitionCounts
import EgWalker.Proofs.Replay.AtomicDeletionVersion
import EgWalker.Proofs.Replay.DeletionCountDelta
import EgWalker.Proofs.Replay.ExecutableReplayBridge

-- Prepare state = author's version (WalkInvariant); preparation succeeds
import EgWalker.Proofs.WalkInvariant.ReachableReplayLaw
import EgWalker.Proofs.WalkInvariant.ReachablePrepareLaw
import EgWalker.Proofs.WalkInvariant.ReplayWalkInvariant
import EgWalker.Proofs.WalkInvariant.PrepareSuccess
import EgWalker.Proofs.WalkInvariant.ReplaySuccess

-- Replay-order independence (adjacent swaps commute)
import EgWalker.Proofs.Reorder.ScheduleIndependence
import EgWalker.Proofs.Reorder.SwapLemmas
import EgWalker.Proofs.Reorder.SwapCommute
import EgWalker.Proofs.Reorder.OrderIndependence

-- Input-permutation independence (permuting the input event list)
import EgWalker.Proofs.Reorder.InputPermutation
import EgWalker.Proofs.Spec.MergedDocument

-- The Fugue tree: the insertion scan inserts at the traversal position
import EgWalker.Proofs.Fugue.SiblingIntegration
import EgWalker.Proofs.Fugue.ScanBlocks
import EgWalker.Proofs.Fugue.OriginsCausal
import EgWalker.Proofs.Fugue.InsertMetadata
import EgWalker.Proofs.Fugue.TreeOrder
import EgWalker.Proofs.Fugue.TraversalStep
import EgWalker.Proofs.Fugue.TreeStructure
import EgWalker.Proofs.Fugue.TreeInsert
import EgWalker.Proofs.Fugue.ReachableTree
import EgWalker.Proofs.Fugue.ScanTree
import EgWalker.Proofs.Fugue.InsertionStep
import EgWalker.Proofs.Fugue.InsertionCases
import EgWalker.Proofs.Fugue.InsertionTraversal

-- Restriction law, insertion position, specification transfer
import EgWalker.Proofs.Spec.InsertionPosition
import EgWalker.Proofs.Spec.RestrictionLaw
import EgWalker.Proofs.Spec.SpecTransfer
import EgWalker.Proofs.Spec.ConditionalSpec
import EgWalker.Proofs.Spec.RestrictedSpec
import EgWalker.Proofs.Spec.SwapFromCanonical
import EgWalker.Proofs.Spec.NonVacuity

-- Main theorem
import EgWalker.Proofs.Correctness

-- History clearing, memoization, partial replay
import EgWalker.Proofs.Optimization.OptimizedEquiv
import EgWalker.Proofs.Optimization.OptimizedFast
import EgWalker.Proofs.Optimization.FastReplayEquiv
import EgWalker.Proofs.Optimization.PartialReplay

-- The basic replay after a critical version; tombstone-run compression
import EgWalker.Proofs.Tombstone.PostCritical
import EgWalker.Proofs.Tombstone.TombstoneCounterexample
import EgWalker.Proofs.Tombstone.TombstoneCompression
import EgWalker.Proofs.Tombstone.TombstoneCompressionReplay
import EgWalker.Proofs.Tombstone.TombstoneOnline

-- Full tombstone clearing, once and repeated
import EgWalker.Proofs.Clearing.SequentialClearing
import EgWalker.Proofs.Clearing.InsertSequentialClearing
import EgWalker.Proofs.Clearing.ClearingScan
import EgWalker.Proofs.Clearing.ClearingShift
import EgWalker.Proofs.Clearing.ClearingInsert
import EgWalker.Proofs.Clearing.ClearingKeys
import EgWalker.Proofs.Clearing.ClearingReplay
import EgWalker.Proofs.Clearing.FullClearing
import EgWalker.Proofs.Clearing.FullClearingSpec
import EgWalker.Proofs.Clearing.RepeatedFullClearing

-- Non-interleaving of typed passages
import EgWalker.Proofs.Interleaving.NonInterleaving
import EgWalker.Proofs.Interleaving.ForwardTyping
import EgWalker.Proofs.Interleaving.BackwardTyping
import EgWalker.Proofs.Interleaving.ContiguityCounterexample

-- Compile-time regression checks
import EgWalker.Proofs.RegressionSmoke

/-!
# Eg-walker proof entrypoint

Import this module for all correctness theorems and compile-time regression
checks. The main theorem `egWalker_satisfies_strong_list_spec`
(`Proofs/Correctness.lean`) is proved for the executable replay, with no
`sorry`. The imports above follow the structure of the argument; see
`PROOF_ARCHITECTURE.md` for the proof and `PROOF_AUDIT.md` for its status.
-/
