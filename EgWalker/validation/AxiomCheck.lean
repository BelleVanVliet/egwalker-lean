import EgWalker
open EgWalker

/-! Axiom check for every main theorem. Run: `lake env lean validation/AxiomCheck.lean`.
Expected: only `propext`, `Classical.choice`, `Quot.sound` (kernel-checked examples: `propext` only). -/

-- the main theorem and the executable it is about
#print egWalkerReplay
#print axioms egWalker_satisfies_strong_list_spec
#print axioms egWalker_strong_list_spec
#print axioms egWalkerReplay_valid_iff_succeeds
-- key steps of the basic correctness proof
#print axioms walkInvariant_of_replay
#print axioms prepare_succeeds
#print axioms prepare_reconstruction
#print axioms executable_correct_insertion_position
#print axioms order_independence
#print axioms insertionTraversalStep_holds
#print axioms restrictionLaw_holds
#print axioms adjacentSwapLaw_holds
-- optimizations
#print axioms optimized_replay_eq
#print axioms egWalkerOpt_satisfies_strong_list_spec
#print axioms criticalAfterFast_eq
#print axioms optimized_fast_eq
#print axioms optimized_memo_eq
#print axioms fast_replay_eq
#print axioms fast_document_eq
#print axioms partial_replay
#print axioms strongListSpec_of_agree
#print axioms egWalkerFast_satisfies_strong_list_spec
#print axioms egWalkerOptMemo_satisfies_strong_list_spec
#print axioms egWalkerOnline_satisfies_strong_list_spec
-- tombstones
#print axioms compressed_replay_eq
#print axioms compressed_document_eq
#print axioms compressed_document_eq_of_critical
#print axioms online_replay_eq
#print axioms online_document_eq
#print axioms tomb_successor_old
#print axioms cleared_document_eq_sequential
#print axioms cleared_document_eq_of_sequentialFrom
#print axioms cleared_document_eq_insertOrdered
#print axioms cleared_document_eq_of_insertOrderedFrom
#print axioms concExample_hypotheses
#print axioms concExample_states_differ
#print axioms clearFail_hfut_not_hbase
#print axioms clearFail_cleared_fails
#print axioms tomb_states_differ
#print axioms tombExample_sequentialFrom
-- unrestricted full clearing (concurrent insertions allowed)
#print axioms cls_cmp
#print axioms scan_rel
#print axioms newRecord_cls
#print axioms pair_insert
#print axioms clear_setup
#print axioms cleared_document_eq
#print axioms cleared_none
#print axioms cleared_document_eq'
#print axioms cleared_document_eq_of_critical
#print axioms fullClearing_document_eq
#print axioms egWalkerFullClearing_satisfies_strong_list_spec
#print axioms fullExample_point
#print axioms fullExample_states_differ
#print axioms fullExample_documents_agree
-- repeated unrestricted full clearing (every critical version)
#print axioms rinv_zero
#print axioms rclear_resetup
#print axioms rclear_sim
#print axioms repeatedClearing_document_eq_of_some
#print axioms repeatedClearing_none
#print axioms repeatedClearing_document_eq
#print axioms egWalkerRepeatedClearing_satisfies_strong_list_spec
#print axioms multiClearExample_points
#print axioms multiClearExample_count
#print axioms multiClearExample_states_differ
#print axioms multiClearExample_differs_from_single
#print axioms multiClearExample_documents_agree
-- non-interleaving
#print axioms concurrent_forward_passages_nonInterleaved
#print axioms typedPassage_treeChain
#print axioms concurrent_passages_nonInterleaved
#print axioms concurrent_typed_passages_nonInterleaved
#print axioms contig_document
-- the simulation framework (proof redesign, December 2026)
#print axioms lockstep
#print axioms forward
#print axioms ifold_invariant
#print axioms two_phase_map_eq
#print axioms PostCritical.step
#print axioms postCritical_setup
#print axioms strongListSpec_of_tagged_eq
#print axioms opt_step
#print axioms fast_step
#print axioms compressed_continuation
#print axioms online_step
#print axioms frel_step
#print axioms cleared_continuation
#print axioms rclear_step
-- input-permutation independence (permuting the input event list)
#print axioms replayEgWalkerState_perm
#print axioms replay_input_permutation
#print axioms replayEgWalker_input_permutation
#print axioms egWalkerReplay_input_permutation
#print axioms topologicalEvents_perm
#print axioms parentVersionIds_perm
#print axioms uniqueIds_of_topologicalEvents
#print axioms structurallyValid_perm
#print axioms replayOptState_input_permutation
#print axioms replayOptFastState_input_permutation
#print axioms replayOptMemoState_input_permutation
#print axioms replayFastState_input_permutation
#print axioms replayCompressedOnline_input_permutation
#print axioms replayFullClearing_input_permutation
#print axioms replayRepeatedClearing_input_permutation
-- the merged document (corollary of the main proof and input-permutation independence)
#print axioms merged_document_correct
#print axioms merged_document_correct_of_perm
