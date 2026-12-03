import EgWalker.Proofs.Replay.VersionsAndCounts

/-!
# CountPreconditions

Proofs carried over verbatim (declarations and their comments) from the
original `EgWalker/Proofs/Correctness.lean`.
-/
namespace EgWalker
-- ============================================================
-- Section AW: Prepare-state count bounds
-- ============================================================

/--
If an allocated insertion belongs to the represented causal
version, its prepare count is strictly positive.

This follows because the insertion contributes one to its
prepare count, and recorded deletions only increase it.
-/
theorem matched_present_insertion_positive
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hpresent : version.contains item.id = true) :
    0 < item.prepareCount := by
  have hcount :=
    present_insertion_has_expected_prepare_count
      state version item hmatch hmem hpresent
  rw [hcount]
  omega

/--
An allocated insertion outside the represented version
cannot be visible in the prepare document.
-/
theorem matched_absent_insertion_not_visible
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (habsent : version.contains item.id = false) :
    visibleInPrepare item = false := by
  have hzero :=
    absent_insertion_has_zero_prepare_count
      state version item hmatch hmem habsent
  simp [visibleInPrepare, hzero]


-- ============================================================
-- Section AX: Insertion transition preconditions
-- ============================================================

/--
If a prepare state matches its causal version, and an
insertion has prepare count one, then no recorded deletion
of that insertion belongs to the current version.
-/
theorem matched_count_one_has_no_active_deletions
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hpresent : version.contains item.id = true)
    (hcount : item.prepareCount = 1) :
    (state.deletions.filter (fun deletion =>
      version.contains deletion.deletionId &&
      (deletion.targetId == item.id))).length = 0 := by
  have hexpected :=
    present_insertion_has_expected_prepare_count
      state version item hmatch hmem hpresent
  omega

/--
Successfully retreating an insertion from a correct
prepare state requires that no recorded deletion of
that insertion is active in the current causal version.
-/
theorem retreatInsertion_requires_no_active_deletions
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (after : MergeItems)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hpresent : version.contains item.id = true)
    (hfind :
      findMergeItem state.items item.id = some item)
    (hretreat :
      retreatInsertion state.items item.id = some after) :
    (state.deletions.filter (fun deletion =>
      version.contains deletion.deletionId &&
      (deletion.targetId == item.id))).length = 0 := by
  have hstep := hretreat
  simp [retreatInsertion, hfind] at hstep

  have hcount : item.prepareCount = 1 :=
    hstep.1

  exact matched_count_one_has_no_active_deletions
    state version item hmatch hmem hpresent hcount

/--
Successfully advancing an insertion from a correct
prepare state requires that the insertion is absent
from the represented causal version.
-/
theorem advanceInsertion_requires_absent_from_version
    (state : MergeState)
    (version : List EventId)
    (item : MergeItem)
    (after : MergeItems)
    (hmatch : PrepareStateMatchesVersion state version)
    (hmem : item ∈ state.items)
    (hfind :
      findMergeItem state.items item.id = some item)
    (hadvance :
      advanceInsertion state.items item.id = some after) :
    version.contains item.id = false := by
  have hstep := hadvance
  simp [advanceInsertion, hfind] at hstep

  have hzero : item.prepareCount = 0 :=
    hstep.1

  cases hpresent : version.contains item.id with
  | false =>
      rfl
  | true =>
      have hpositive :
          0 < item.prepareCount :=
        matched_present_insertion_positive
          state version item hmatch hmem hpresent
      omega


-- ============================================================
-- Section AY: Scheduler identity and no-op correctness
-- ============================================================

/--
When the old and new versions are identical, no event
needs to be retreated.
-/
theorem eventsToRetreat_same_version
    (applied : EventGraph)
    (version : List EventId) :
    eventsToRetreat applied version version = [] := by
  unfold eventsToRetreat
  have hfalse : ∀ event : Event,
      (version.contains event.id &&
        !(version.contains event.id)) = false := by
    intro event
    cases h : version.contains event.id <;> simp
  simp [hfalse]

/--
When the old and new versions are identical, no event
needs to be advanced.
-/
theorem eventsToAdvance_same_version
    (applied : EventGraph)
    (version : List EventId) :
    eventsToAdvance applied version version = [] := by
  unfold eventsToAdvance
  have hfalse : ∀ event : Event,
      (version.contains event.id &&
        !(version.contains event.id)) = false := by
    intro event
    cases h : version.contains event.id <;> simp
  simp [hfalse]

/--
Changing the prepare version to itself succeeds and
returns the original merge state unchanged.

No retreat or advance operation is performed.
-/
theorem changePrepareVersion_same_version
    (state : MergeState)
    (applied : EventGraph)
    (version : List EventId) :
    changePrepareVersion state applied
      version version = some state := by
  simp [changePrepareVersion,
    eventsToRetreat_same_version,
    eventsToAdvance_same_version]


/--
If the next event's causal parent version is already
the current prepare version, and all its parents have
been applied, preparing for that event changes nothing.
-/
theorem prepareForEvent_same_version
    (state : MergeState)
    (fullGraph applied : EventGraph)
    (currentVersion : List EventId)
    (next : Event)
    (hsame :
      parentVersionIds fullGraph next = currentVersion)
    (havailable :
      (parentVersionIds fullGraph next).all
        (fun id =>
          applied.any (fun event => event.id == id)) = true) :
    prepareForEvent state fullGraph applied
      currentVersion next = some state := by
  have hparents :
      ∀ x, x ∈ currentVersion →
        ∃ event, event ∈ applied ∧
          (event.id == x) = true := by
    intro x hx

    have hall :
        ∀ id ∈ parentVersionIds fullGraph next,
          (applied.any (fun event => event.id == id)) = true := by
      simpa only [List.all_eq_true] using havailable

    have hmem :
        x ∈ parentVersionIds fullGraph next := by
      simpa only [hsame] using hx

    have hany := hall x hmem
    simpa only [List.any_eq_true] using hany

  unfold prepareForEvent
  simp only [hsame]

  have hvalid :
      (currentVersion.all
        (fun id => applied.any (fun event => event.id == id))) = true := by
    simpa only [hsame] using havailable

  simp [hvalid, changePrepareVersion_same_version]

end EgWalker
