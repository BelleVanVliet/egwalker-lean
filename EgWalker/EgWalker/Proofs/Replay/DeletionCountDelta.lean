import EgWalker.Proofs.Replay.AtomicDeletionVersion

/-!
# Exact deletion-count changes

A single recorded deletion changes its target's expected prepare
count by exactly one when its membership changes. The deletion log
can be in any order; uniqueness identifies the one changed record.
-/
namespace EgWalker

/-- Activating one unique deletion adds exactly one contribution. -/
private theorem deletion_filter_adds_one_at_unique_id
    (records : List RecordedDeletion)
    (oldVersion newVersion : List EventId)
    (changed target : EventId) :
    (records.map RecordedDeletion.deletionId).Nodup →
    (∃ record, record ∈ records ∧
      record.deletionId = changed ∧ record.targetId = target) →
    OnlyEventMembershipChanges oldVersion newVersion changed →
    oldVersion.contains changed = false →
    newVersion.contains changed = true →
    (records.filter (fun r =>
      newVersion.contains r.deletionId &&
        (r.targetId == target))).length =
    (records.filter (fun r =>
      oldVersion.contains r.deletionId &&
        (r.targetId == target))).length + 1 := by
  induction records with
  | nil =>
      intro _ hexists _ _ _
      obtain ⟨r, hr, _, _⟩ := hexists
      cases hr
  | cons head tail ih =>
      intro hunique hexists hother hold hnew
      have hnot : head.deletionId ∉
          tail.map RecordedDeletion.deletionId :=
        (List.nodup_cons.mp hunique).1
      have htailUnique :
          (tail.map RecordedDeletion.deletionId).Nodup :=
        (List.nodup_cons.mp hunique).2
      obtain ⟨record, hrecord, hid, htarget⟩ := hexists
      rcases List.mem_cons.mp hrecord with hhead | htail
      · subst record
        have htailOther : ∀ r, r ∈ tail →
            oldVersion.contains r.deletionId =
              newVersion.contains r.deletionId := by
          intro r hr
          apply hother r.deletionId
          intro heq
          apply hnot
          rw [hid, ← heq]
          exact List.mem_map.mpr ⟨r, hr, rfl⟩
        have hrest := countFilter_stable
          tail oldVersion newVersion target htailOther
        have hnewHead :
            (newVersion.contains head.deletionId &&
              (head.targetId == target)) = true := by
          have htargetSelf : (target == target) = true := by
            cases target with
            | mk replica seq =>
                change (replica == replica && seq == seq) = true
                simp
          simp [hid, htarget, hnew, htargetSelf]
        have holdHead :
            (oldVersion.contains head.deletionId &&
              (head.targetId == target)) = false := by
          simp [hid, hold]
        exact deletion_filter_adds_one
          head tail oldVersion newVersion target
          hnewHead holdHead hrest
      · have hheadNe : head.deletionId ≠ changed := by
          intro heq
          apply hnot
          rw [heq]
          exact List.mem_map.mpr ⟨record, htail, hid⟩
        have hheadSame :
            (oldVersion.contains head.deletionId &&
              (head.targetId == target)) =
            (newVersion.contains head.deletionId &&
              (head.targetId == target)) := by
          rw [hother head.deletionId hheadNe]
        have htailDelta := ih htailUnique
          ⟨record, htail, hid, htarget⟩
          hother hold hnew
        simp only [List.filter_cons]
        rw [hheadSame]
        cases hp :
          (newVersion.contains head.deletionId &&
            (head.targetId == target)) <;>
          simp <;> omega

/-- The target's expected count increases by exactly one. -/
theorem expected_count_adds_recorded_deletion
    (state : MergeState)
    (oldVersion newVersion : List EventId)
    (changed : EventId) (item : MergeItem)
    (hunique : UniqueRecordedDeletionIds state)
    (hlookup :
      recordedDeletionTarget state changed = some item.id)
    (hstep :
      OnlyEventMembershipChanges oldVersion newVersion changed)
    (holdEvent : oldVersion.contains changed = false)
    (hnewEvent : newVersion.contains changed = true)
    (holdItem : oldVersion.contains item.id = true)
    (hnewItem : newVersion.contains item.id = true) :
    expectedPrepareCount state newVersion item =
      expectedPrepareCount state oldVersion item + 1 := by
  obtain ⟨record, hrecord, hid, htarget⟩ :=
    recorded_deletion_lookup_has_witness
      state changed item.id hlookup
  have hdelta := deletion_filter_adds_one_at_unique_id
    state.deletions oldVersion newVersion changed item.id
    hunique ⟨record, hrecord, hid, htarget⟩
    hstep holdEvent hnewEvent
  unfold expectedPrepareCount
  simp only [holdItem, hnewItem, ↓reduceIte]
  omega

/-- Deactivation removes exactly one contribution. -/
theorem expected_count_removes_recorded_deletion
    (state : MergeState)
    (oldVersion newVersion : List EventId)
    (changed : EventId) (item : MergeItem)
    (hunique : UniqueRecordedDeletionIds state)
    (hlookup :
      recordedDeletionTarget state changed = some item.id)
    (hstep :
      OnlyEventMembershipChanges oldVersion newVersion changed)
    (holdEvent : oldVersion.contains changed = true)
    (hnewEvent : newVersion.contains changed = false)
    (holdItem : oldVersion.contains item.id = true)
    (hnewItem : newVersion.contains item.id = true) :
    expectedPrepareCount state oldVersion item =
      expectedPrepareCount state newVersion item + 1 := by
  exact expected_count_adds_recorded_deletion
    state newVersion oldVersion changed item
    hunique hlookup
    (by intro id hne; exact (hstep id hne).symm)
    hnewEvent holdEvent hnewItem holdItem

/-- The concrete advance-version operation adds the contribution. -/
theorem expected_count_adds_advanced_deletion
    (state : MergeState) (version : List EventId)
    (event : Event) (item : MergeItem)
    (hunique : UniqueRecordedDeletionIds state)
    (hlookup :
      recordedDeletionTarget state event.id = some item.id)
    (hnew : version.contains event.id = false)
    (hitem : version.contains item.id = true)
    (hne : item.id ≠ event.id) :
    expectedPrepareCount state
      (advanceVersionStep version event) item =
      expectedPrepareCount state version item + 1 := by
  have hstep :=
    advance_version_step_only_changes_own_id version event
  have hnewEvent :
      (advanceVersionStep version event).contains event.id =
        true := by
    apply (insertion_contains_iff_mem
      (advanceVersionStep version event) event.id).mpr
    simp [advanceVersionStep]
  have hnewItem :
      (advanceVersionStep version event).contains item.id =
        true :=
    (hstep item.id hne).symm.trans hitem
  exact expected_count_adds_recorded_deletion
    state version (advanceVersionStep version event)
    event.id item hunique hlookup hstep
    hnew hnewEvent hitem hnewItem

/-! ## Combine expected counts with executable counter changes -/

/-- The actual +1 update matches the mathematical version change. -/
theorem deletion_advance_target_count_of_unique_record
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (changed : EventId) (oldItem newItem : MergeItem)
    (hunique : UniqueRecordedDeletionIds before)
    (hlookup :
      recordedDeletionTarget before changed = some oldItem.id)
    (hstep :
      OnlyEventMembershipChanges oldVersion newVersion changed)
    (holdEvent : oldVersion.contains changed = false)
    (hnewEvent : newVersion.contains changed = true)
    (holdItem : oldVersion.contains oldItem.id = true)
    (hnewItem : newVersion.contains oldItem.id = true)
    (hcorrect : oldItem.prepareCount =
      expectedPrepareCount before oldVersion oldItem)
    (hupdate :
      newItem.prepareCount = oldItem.prepareCount + 1)
    (hidentity : newItem.id = oldItem.id)
    (hrecords : after.deletions = before.deletions) :
    newItem.prepareCount =
      expectedPrepareCount after newVersion newItem := by
  exact deletion_advance_target_count_correct
    before after oldVersion newVersion oldItem newItem
    hcorrect hupdate hidentity hrecords
    (expected_count_adds_recorded_deletion
      before oldVersion newVersion changed oldItem
      hunique hlookup hstep holdEvent hnewEvent
      holdItem hnewItem)

/-- The actual -1 update matches the mathematical version change. -/
theorem deletion_retreat_target_count_of_unique_record
    (before after : MergeState)
    (oldVersion newVersion : List EventId)
    (changed : EventId) (oldItem newItem : MergeItem)
    (hunique : UniqueRecordedDeletionIds before)
    (hlookup :
      recordedDeletionTarget before changed = some oldItem.id)
    (hstep :
      OnlyEventMembershipChanges oldVersion newVersion changed)
    (holdEvent : oldVersion.contains changed = true)
    (hnewEvent : newVersion.contains changed = false)
    (holdItem : oldVersion.contains oldItem.id = true)
    (hnewItem : newVersion.contains oldItem.id = true)
    (hcorrect : oldItem.prepareCount =
      expectedPrepareCount before oldVersion oldItem)
    (hupdate :
      oldItem.prepareCount = newItem.prepareCount + 1)
    (hidentity : newItem.id = oldItem.id)
    (hrecords : after.deletions = before.deletions) :
    newItem.prepareCount =
      expectedPrepareCount after newVersion newItem := by
  exact deletion_retreat_target_count_correct
    before after oldVersion newVersion oldItem newItem
    hcorrect hupdate hidentity hrecords
    (expected_count_removes_recorded_deletion
      before oldVersion newVersion changed oldItem
      hunique hlookup hstep holdEvent hnewEvent
      holdItem hnewItem)


/-! ## Target correctness from successful recorded transitions -/

/-- Every item with the target ID after a mapped replacement is the
    chosen replacement. No unique-item-ID assumption is required. -/
theorem map_replaced_target_is_replacement
    (items after : MergeItems) (target : EventId)
    (replacement item : MergeItem)
    (hreplacement : replacement.id = target)
    (hshape : after = items.map (fun old =>
      if old.id == target then replacement else old))
    (hmem : item ∈ after) (hid : item.id = target) :
    item = replacement := by
  rw [hshape] at hmem
  obtain ⟨old, _, heq⟩ := List.mem_map.mp hmem
  by_cases hselected : (old.id == target) = true
  · have hrep : replacement = item := by
      simpa [hselected] using heq
    exact hrep.symm
  · have hold : old = item := by
      simpa [hselected] using heq
    have htrue : (old.id == target) = true := by
      have hsame : old.id = target := by
        rw [hold]
        exact hid
      rw [hsame]
      cases target with
      | mk replica seq =>
          change (replica == replica && seq == seq) = true
          simp
    exact (hselected htrue).elim

/-- A successful recorded advance establishes the target-count
    equation for every resulting item with the selected target ID. -/
theorem recorded_advance_target_matches_version
    (before after : MergeState) (deletionId target : EventId)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : advanceRecordedDeletion before deletionId = some after)
    (hlookup : recordedDeletionTarget before deletionId = some target)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion deletionId)
    (holdChanged : oldVersion.contains deletionId = false)
    (hnewChanged : newVersion.contains deletionId = true)
    (hneq : target ≠ deletionId)
    (hbefore : PrepareStateMatchesVersion before oldVersion) :
    ∀ item, item ∈ after.items → item.id = target →
      item.prepareCount = expectedPrepareCount after newVersion item := by
  obtain ⟨found, original, hfound, horiginal, hmem, hpositive,
    hmap, hrecords⟩ := recordedAdvance_count_update
      before after deletionId hrun
  have hfoundEq : found = target := by
    rw [hlookup] at hfound
    cases hfound
    rfl
  have hid : original.id = target := horiginal.trans hfoundEq
  have hpresentOld : oldVersion.contains original.id = true := by
    cases hp : oldVersion.contains original.id with
    | true => rfl
    | false =>
        have hzero := matched_insertion_absent_has_zero_count
          before oldVersion original hbefore hmem hp
        omega
  have hpresentNew : newVersion.contains original.id = true := by
    have hdiff : original.id ≠ deletionId := by
      rw [hid]
      exact hneq
    calc
      newVersion.contains original.id =
          oldVersion.contains original.id :=
        (hstep original.id hdiff).symm
      _ = true := hpresentOld
  have hlookupOriginal :
      recordedDeletionTarget before deletionId = some original.id := by
    simpa [hid] using hlookup
  let replacement : MergeItem :=
    { original with prepareCount := original.prepareCount + 1 }
  have hreplacement : replacement.id = target := by
    simp [replacement, hid]
  have htargetCorrect :
      replacement.prepareCount =
        expectedPrepareCount after newVersion replacement := by
    exact deletion_advance_target_count_of_unique_record
      before after oldVersion newVersion deletionId original replacement
      hunique hlookupOriginal hstep holdChanged hnewChanged
      hpresentOld hpresentNew (hbefore original hmem)
      (by simp [replacement]) (by simp [replacement]) hrecords
  have hshape : after.items = before.items.map (fun old =>
      if old.id == target then replacement else old) := by
    simpa [hfoundEq, replacement] using hmap
  intro item hitem hitemId
  have hsame := map_replaced_target_is_replacement
    before.items after.items target replacement item
    hreplacement hshape hitem hitemId
  rw [hsame]
  exact htargetCorrect

/-- A successful recorded retreat also establishes target-count
    correctness, now with one deletion contribution removed. -/
theorem recorded_retreat_target_matches_version
    (before after : MergeState) (deletionId target : EventId)
    (oldVersion newVersion : List EventId)
    (hunique : UniqueRecordedDeletionIds before)
    (hrun : retreatRecordedDeletion before deletionId = some after)
    (hlookup : recordedDeletionTarget before deletionId = some target)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion deletionId)
    (holdChanged : oldVersion.contains deletionId = true)
    (hnewChanged : newVersion.contains deletionId = false)
    (hneq : target ≠ deletionId)
    (hbefore : PrepareStateMatchesVersion before oldVersion) :
    ∀ item, item ∈ after.items → item.id = target →
      item.prepareCount = expectedPrepareCount after newVersion item := by
  obtain ⟨found, original, hfound, horiginal, hmem, hlarge,
    hmap, hrecords⟩ := recordedRetreat_count_update
      before after deletionId hrun
  have hfoundEq : found = target := by
    rw [hlookup] at hfound
    cases hfound
    rfl
  have hid : original.id = target := horiginal.trans hfoundEq
  have hpresentOld : oldVersion.contains original.id = true := by
    cases hp : oldVersion.contains original.id with
    | true => rfl
    | false =>
        have hzero := matched_insertion_absent_has_zero_count
          before oldVersion original hbefore hmem hp
        omega
  have hpresentNew : newVersion.contains original.id = true := by
    have hdiff : original.id ≠ deletionId := by
      rw [hid]
      exact hneq
    calc
      newVersion.contains original.id =
          oldVersion.contains original.id :=
        (hstep original.id hdiff).symm
      _ = true := hpresentOld
  have hlookupOriginal :
      recordedDeletionTarget before deletionId = some original.id := by
    simpa [hid] using hlookup
  let replacement : MergeItem :=
    { original with prepareCount := original.prepareCount - 1 }
  have hreplacement : replacement.id = target := by
    simp [replacement, hid]
  have htargetCorrect :
      replacement.prepareCount =
        expectedPrepareCount after newVersion replacement := by
    exact deletion_retreat_target_count_of_unique_record
      before after oldVersion newVersion deletionId original replacement
      hunique hlookupOriginal hstep holdChanged hnewChanged
      hpresentOld hpresentNew (hbefore original hmem)
      (by simp [replacement]; omega)
      (by simp [replacement]) hrecords
  have hshape : after.items = before.items.map (fun old =>
      if old.id == target then replacement else old) := by
    simpa [hfoundEq, replacement] using hmap
  intro item hitem hitemId
  have hsame := map_replaced_target_is_replacement
    before.items after.items target replacement item
    hreplacement hshape hitem hitemId
  rw [hsame]
  exact htargetCorrect

/-! ## Whole-state invariants for executable deletion steps -/

/-- Advancing one deletion preserves the entire prepare-count invariant.
    Target arithmetic is derived, rather than assumed as a hypothesis. -/
theorem advance_applied_deletion_preserves_count_invariant
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat)
    (oldVersion newVersion : List EventId)
    (huniqueGraph : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (huniqueDeletions : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : advanceAppliedEvent before event = some after)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion event.id)
    (holdChanged : oldVersion.contains event.id = false)
    (hnewChanged : newVersion.contains event.id = true)
    (hbefore : PrepareStateMatchesVersion before oldVersion) :
    PrepareStateMatchesVersion after newVersion := by
  have hrecorded : advanceRecordedDeletion before event.id = some after := by
    simpa [advanceAppliedEvent, hdelete] using hrun
  obtain ⟨target, original, hlookup, hid, hmem, _, _, _⟩ :=
    recordedAdvance_count_update before after event.id hrecorded
  have hneq : target ≠ event.id := by
    intro hcollision
    have hitemNe := insertion_item_id_ne_deletion_event_id
      applied before huniqueGraph horigins event hevent index hdelete
      original hmem
    apply hitemNe
    exact hid.trans hcollision
  have htarget := recorded_advance_target_matches_version
    before after event.id target oldVersion newVersion
    huniqueDeletions hrecorded hlookup hstep
    holdChanged hnewChanged hneq hbefore
  exact advanceAppliedDeletion_atomic_count_invariant
    applied before after event index oldVersion newVersion target
    huniqueGraph horigins huniqueDeletions hevent hdelete hrun
    hlookup hstep hbefore htarget

/-- Retreating one deletion likewise preserves the complete
    prepare-count invariant, without assuming target correctness. -/
theorem retreat_applied_deletion_preserves_count_invariant
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat)
    (oldVersion newVersion : List EventId)
    (huniqueGraph : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (huniqueDeletions : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : retreatAppliedEvent before event = some after)
    (hstep : OnlyEventMembershipChanges oldVersion newVersion event.id)
    (holdChanged : oldVersion.contains event.id = true)
    (hnewChanged : newVersion.contains event.id = false)
    (hbefore : PrepareStateMatchesVersion before oldVersion) :
    PrepareStateMatchesVersion after newVersion := by
  have hrecorded : retreatRecordedDeletion before event.id = some after := by
    simpa [retreatAppliedEvent, hdelete] using hrun
  obtain ⟨target, original, hlookup, hid, hmem, _, _, _⟩ :=
    recordedRetreat_count_update before after event.id hrecorded
  have hneq : target ≠ event.id := by
    intro hcollision
    have hitemNe := insertion_item_id_ne_deletion_event_id
      applied before huniqueGraph horigins event hevent index hdelete
      original hmem
    apply hitemNe
    exact hid.trans hcollision
  have htarget := recorded_retreat_target_matches_version
    before after event.id target oldVersion newVersion
    huniqueDeletions hrecorded hlookup hstep
    holdChanged hnewChanged hneq hbefore
  exact retreatAppliedDeletion_atomic_count_invariant
    applied before after event index oldVersion newVersion target
    huniqueGraph horigins huniqueDeletions hevent hdelete hrun
    hlookup hstep hbefore htarget


/-! ## Executable version steps and bundled deletion invariants -/

/-- A deletion advance preserves expected counts for the version
    obtained by prepending the event ID. -/
theorem advance_deletion_actual_version_preserves_counts
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat) (version : List EventId)
    (hgraph : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hunique : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : advanceAppliedEvent before event = some after)
    (hfresh : version.contains event.id = false)
    (hbefore : PrepareStateMatchesVersion before version) :
    PrepareStateMatchesVersion after
      (advanceVersionStep version event) := by
  have hnew : (advanceVersionStep version event).contains event.id = true := by
    apply (insertion_contains_iff_mem
      (advanceVersionStep version event) event.id).mpr
    simp [advanceVersionStep]
  exact advance_applied_deletion_preserves_count_invariant
    applied before after event index
    version (advanceVersionStep version event)
    hgraph horigins hunique hevent hdelete hrun
    (advance_version_step_only_changes_own_id version event)
    hfresh hnew hbefore

/-- A deletion retreat of a prepended event reverses the
    version update. No arbitrary List.erase assumption is needed. -/
theorem retreat_deletion_cons_version_preserves_counts
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat) (version : List EventId)
    (hgraph : UniqueIds applied)
    (horigins : InsertionItemProvenance applied before)
    (hunique : UniqueRecordedDeletionIds before)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : retreatAppliedEvent before event = some after)
    (habsent : version.contains event.id = false)
    (hbefore : PrepareStateMatchesVersion before
      (advanceVersionStep version event)) :
    PrepareStateMatchesVersion after version := by
  have hold : (advanceVersionStep version event).contains event.id = true := by
    apply (insertion_contains_iff_mem
      (advanceVersionStep version event) event.id).mpr
    simp [advanceVersionStep]
  have hstep : OnlyEventMembershipChanges
      (advanceVersionStep version event) version event.id := by
    intro id hne
    exact (advance_version_step_only_changes_own_id
      version event id hne).symm
  exact retreat_applied_deletion_preserves_count_invariant
    applied before after event index
    (advanceVersionStep version event) version
    hgraph horigins hunique hevent hdelete hrun
    hstep hold habsent hbefore

/-- The four invariants needed during deletion preparation. -/
def DeletionPrepareBundle
    (applied : EventGraph) (state : MergeState)
    (version : List EventId) : Prop :=
  PrepareStateMatchesVersion state version ∧
  InsertionItemProvenance applied state ∧
  DeletionTargetsAllocated state ∧
  UniqueRecordedDeletionIds state

/-- A successful deletion advance preserves all four invariants. -/
theorem advance_deletion_preserves_bundle
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat) (version : List EventId)
    (hgraph : UniqueIds applied)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : advanceAppliedEvent before event = some after)
    (hfresh : version.contains event.id = false)
    (hbefore : DeletionPrepareBundle applied before version) :
    DeletionPrepareBundle applied after
      (advanceVersionStep version event) := by
  rcases hbefore with ⟨hcount, horigins, htargets, hunique⟩
  have hnextCount := advance_deletion_actual_version_preserves_counts
    applied before after event index version
    hgraph horigins hunique hevent hdelete hrun hfresh hcount
  obtain ⟨hnextOrigins, hnextTargets⟩ :=
    advanceAppliedEvent_preserves_provenance_and_targets
      applied before after event horigins htargets hrun
  have hnextUnique := unique_recorded_ids_advance
    before after event hunique hrun
  exact ⟨hnextCount, hnextOrigins, hnextTargets, hnextUnique⟩

/-- Retreating a deletion from the head of a version also
    preserves the complete invariant bundle. -/
theorem retreat_deletion_cons_preserves_bundle
    (applied : EventGraph) (before after : MergeState)
    (event : Event) (index : Nat) (version : List EventId)
    (hgraph : UniqueIds applied)
    (hevent : event ∈ applied)
    (hdelete : event.op = .delete index)
    (hrun : retreatAppliedEvent before event = some after)
    (habsent : version.contains event.id = false)
    (hbefore : DeletionPrepareBundle applied before
      (advanceVersionStep version event)) :
    DeletionPrepareBundle applied after version := by
  rcases hbefore with ⟨hcount, horigins, htargets, hunique⟩
  have hnextCount := retreat_deletion_cons_version_preserves_counts
    applied before after event index version
    hgraph horigins hunique hevent hdelete hrun habsent hcount
  obtain ⟨hnextOrigins, hnextTargets⟩ :=
    retreatAppliedEvent_preserves_provenance_and_targets
      applied before after event horigins htargets hrun
  have hnextUnique := unique_recorded_ids_retreat
    before after event hunique hrun
  exact ⟨hnextCount, hnextOrigins, hnextTargets, hnextUnique⟩

/-- A successful sequence of deletion advances preserves the
    bundled invariant when the scheduler supplies event legality
    and freshness at each reachable step. -/
theorem advance_deletion_fold_preserves_bundle
    (applied events : EventGraph)
    (start finish : MergeState) (version : List EventId)
    (hgraph : UniqueIds applied)
    (hlegal : ∀ (s t : MergeState) (event : Event)
      (v : List EventId),
      DeletionPrepareBundle applied s v →
      advanceAppliedEvent s event = some t →
      event ∈ applied ∧
        ∃ index, event.op = .delete index ∧
          v.contains event.id = false)
    (hstart : DeletionPrepareBundle applied start version)
    (hrun : events.foldlM advanceAppliedEvent start = some finish) :
    DeletionPrepareBundle applied finish
      (events.foldl advanceVersionStep version) := by
  apply foldlM_tracks_version
    events advanceAppliedEvent advanceVersionStep
    (DeletionPrepareBundle applied)
    (by
      intro s t event v hstate hstep
      obtain ⟨hevent, index, hdelete, hfresh⟩ :=
        hlegal s t event v hstate hstep
      exact advance_deletion_preserves_bundle
        applied s t event index v hgraph
        hevent hdelete hstep hfresh hstate)
    start finish version hstart hrun

end EgWalker
