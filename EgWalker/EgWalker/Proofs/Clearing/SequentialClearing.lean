import EgWalker.Proofs.Tombstone.PostCritical
import EgWalker.Proofs.Tombstone.TombstoneCounterexample

/-!
# Full tombstone clearing in a sequential continuation

`replayClearedAt G k` (`EgWalker/Optimized.lean`) replays `k` scheduled events,
drops **every** tombstone (`clearTombstones`), then continues. Literal state
equality with the basic replay is false (`tomb_states_differ`), because new
records may get a different `rightParent`.

Here the clearing point is critical, and every later event's parent version
contains all previously scheduled events (a *sequential continuation*). Then
all records stay present in every prepare state, so the insertion scan never
inspects a concurrent record and never reads `rightParent`. Up to
`rightParent`, the cleared replay is the basic replay with the old tombstones
removed. In particular the documents agree (`cleared_document_eq_sequential`).

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## Forgetting `rightParent` -/

/-- Forget a record's `rightParent`. Full clearing preserves record lists
    only up to this erasure (`tomb_states_differ`). -/
def eraseRP (x : MergeItem) : MergeItem := { x with rightParent := none }

def eraseRPs (L : MergeItems) : MergeItems := L.map eraseRP

theorem eraseRPs_dropIds (T : List EventId) (L : MergeItems) :
    dropIds T (eraseRPs L) = eraseRPs (dropIds T L) := by
  unfold dropIds eraseRPs; rw [List.filter_map]; rfl

theorem eraseRPs_length (L : MergeItems) : (eraseRPs L).length = L.length := by
  simp [eraseRPs]

theorem eraseRPs_getElem? (L : MergeItems) (k : Nat) : (eraseRPs L)[k]? = L[k]?.map eraseRP := by
  simp [eraseRPs]

theorem recordIndexAtPrepareIndex_erase (L : MergeItems) (n : Nat) :
    recordIndexAtPrepareIndex (eraseRPs L) n = recordIndexAtPrepareIndex L n := by
  unfold recordIndexAtPrepareIndex
  rw [eraseRPs_length]
  congr 2
  funext i
  rw [eraseRPs_getElem?]
  cases L[i]? <;> rfl

theorem filter_vis_erase (L : MergeItems) :
    ((eraseRPs L).filter visibleInPrepare) = eraseRPs (L.filter visibleInPrepare) := by
  unfold eraseRPs; rw [List.filter_map]; rfl

theorem prepareGapIndex_erase (L : MergeItems) (i : Nat) :
    prepareGapIndex (eraseRPs L) i = prepareGapIndex L i := by
  unfold prepareGapIndex
  rw [filter_vis_erase, eraseRPs_length, recordIndexAtPrepareIndex_erase]

theorem insertionAtPrepareIndex_erase (L : MergeItems) (i : Nat) :
    insertionAtPrepareIndex (eraseRPs L) i = insertionAtPrepareIndex L i := by
  unfold insertionAtPrepareIndex
  rw [filter_vis_erase, eraseRPs_getElem?, Option.map_map]; rfl

theorem resolveDeletion_erase (L : MergeItems) (did : EventId) (i : Nat) :
    resolveDeletion (eraseRPs L) did i = resolveDeletion L did i := by
  unfold resolveDeletion; rw [insertionAtPrepareIndex_erase]

theorem findMergeItem_erase (L : MergeItems) (id : EventId) :
    findMergeItem (eraseRPs L) id = (findMergeItem L id).map eraseRP := by
  unfold findMergeItem eraseRPs; rw [List.find?_map]; rfl

theorem firstPresentAfter_erase (L : MergeItems) (g : Nat) :
    firstPresentAfter (eraseRPs L) g = (firstPresentAfter L g).map eraseRP := by
  unfold firstPresentAfter eraseRPs; rw [← List.map_drop, List.find?_map]; rfl

theorem insertionRightParent_erase (L : MergeItems) (g : Nat) (left : Option EventId) :
    insertionRightParent (eraseRPs L) g left = insertionRightParent L g left := by
  unfold insertionRightParent
  rw [firstPresentAfter_erase]
  cases firstPresentAfter L g <;> rfl

theorem newRecord_erase (L : MergeItems) (id : EventId) (v : Char) (g : Nat) :
    newRecord (eraseRPs L) id v g = newRecord L id v g := by
  unfold newRecord insertOrigins
  simp only [eraseRPs_getElem?, Option.map_map, insertionRightParent_erase]
  rfl

/-- With every record present, the scan stops at once. -/
theorem scan_trivial (L : MergeItems) (n : MergeItem) (g : Nat)
    (hc : ∀ x ∈ L, x.prepareCount ≠ 0) : scanInsertionGap L n g = g :=
  scanInsertionGap_stops L n g hc

/-! ## Insertion and deletion ignore `rightParent` when every record is present -/

theorem applyNewInsertion_eq (s : MergeState) (id : EventId) (i : Nat) (v : Char) :
    applyNewInsertion s id i v =
      if (findMergeItem s.items id).isSome then none else
        (prepareGapIndex s.items i).map (fun g =>
          ({ s with items := (s.items.insertIdx (scanInsertionGap s.items (newRecord s.items id v g) g) (newRecord s.items id v g)) } : MergeState)) := by
  unfold applyNewInsertion
  split
  · rfl
  · cases prepareGapIndex s.items i <;> rfl

theorem counts_of_erase (L1 L2 : MergeItems) (h : eraseRPs L1 = eraseRPs L2)
    (hc : ∀ x ∈ L1, x.prepareCount ≠ 0) : ∀ x ∈ L2, x.prepareCount ≠ 0 := by
  intro x hx
  have : eraseRP x ∈ eraseRPs L1 := by rw [h]; exact List.mem_map_of_mem hx
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp this
  have := hc y hy
  have hpc : y.prepareCount = x.prepareCount := by
    have := congrArg MergeItem.prepareCount hyx; exact this
  omega

theorem applyNewInsertion_congr (s1 s2 : MergeState) (h : eraseRPs s1.items = eraseRPs s2.items)
    (hc : ∀ x ∈ s1.items, x.prepareCount ≠ 0) (id : EventId) (i : Nat) (v : Char) :
    (applyNewInsertion s1 id i v).map (fun m => eraseRPs m.items) =
      (applyNewInsertion s2 id i v).map (fun m => eraseRPs m.items) := by
  have hc2 := counts_of_erase _ _ h hc
  have hf : (findMergeItem s1.items id).isSome = (findMergeItem s2.items id).isSome := by
    have := congrArg (fun L => (findMergeItem L id).isSome) h
    simpa [findMergeItem_erase] using this
  have hg : prepareGapIndex s1.items i = prepareGapIndex s2.items i := by
    rw [← prepareGapIndex_erase, h, prepareGapIndex_erase]
  have hn : ∀ g, newRecord s1.items id v g = newRecord s2.items id v g := by
    intro g; rw [← newRecord_erase, h, newRecord_erase]
  have hlen : s1.items.length = s2.items.length := by
    rw [← eraseRPs_length, h, eraseRPs_length]
  rw [applyNewInsertion_eq, applyNewInsertion_eq, hf, hg]
  split
  · rfl
  · cases hgap : prepareGapIndex s2.items i with
    | none => rfl
    | some g =>
        have hgl := (prepareGapIndex_spec _ _ _ hgap).1
        simp only [Option.map_some, Option.some.injEq]
        rw [scan_trivial _ _ _ hc, scan_trivial _ _ _ hc2, hn g]
        unfold eraseRPs at h ⊢
        rw [map_insertIdx' _ _ _ _ (by omega), map_insertIdx' _ _ _ _ hgl, h]

theorem replaceMergeItem_erase (L : MergeItems) (y : MergeItem) :
    (replaceMergeItem L y).map eraseRPs = replaceMergeItem (eraseRPs L) (eraseRP y) := by
  unfold replaceMergeItem
  have hany : (eraseRPs L).any (fun item => item.id == (eraseRP y).id) =
      L.any (fun item => item.id == y.id) := by
    unfold eraseRPs; rw [List.any_map]; rfl
  rw [hany]
  split
  · simp only [Option.map_some, Option.some.injEq]
    unfold eraseRPs
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro x _
    by_cases hx : (x.id == y.id) = true
    · simp only [Function.comp, hx, ite_true]
      have : ((eraseRP x).id == (eraseRP y).id) = true := hx
      rw [ite_eq_left this]
    · simp only [Function.comp, hx, Bool.false_eq_true, ite_false]
      have : ¬ ((eraseRP x).id == (eraseRP y).id) = true := hx
      rw [ite_eq_right this]
  · rfl

theorem applyNewDeletion_congr (s1 s2 : MergeState) (h : eraseRPs s1.items = eraseRPs s2.items)
    (did : EventId)
    (hdup : (recordedDeletionTarget s1 did).isSome = (recordedDeletionTarget s2 did).isSome)
    (j : Nat) :
    (applyNewDeletion s1 did j).map (fun m => eraseRPs m.items) =
      (applyNewDeletion s2 did j).map (fun m => eraseRPs m.items) := by
  have hr : resolveDeletion s1.items did j = resolveDeletion s2.items did j := by
    rw [← resolveDeletion_erase, h, resolveDeletion_erase]
  have hfind : ∀ t, (findMergeItem s1.items t).map eraseRP = (findMergeItem s2.items t).map eraseRP := by
    intro t; rw [← findMergeItem_erase, h, findMergeItem_erase]
  unfold applyNewDeletion
  rw [hdup, hr]
  split
  · rfl
  · cases hres : resolveDeletion s2.items did j with
    | none => rfl
    | some del =>
        have hf := hfind del.targetId
        cases h1 : findMergeItem s1.items del.targetId with
        | none =>
            cases h2 : findMergeItem s2.items del.targetId with
            | none => simp [h1, h2]
            | some _ => rw [h1, h2] at hf; cases hf
        | some it1 =>
            cases h2 : findMergeItem s2.items del.targetId with
            | none => rw [h1, h2] at hf; cases hf
            | some it2 =>
                rw [h1, h2] at hf
                simp only [Option.map_some, Option.some.injEq] at hf
                have hpc : it1.prepareCount = it2.prepareCount := by
                  have := congrArg MergeItem.prepareCount hf; exact this
                have hupd : eraseRP { it1 with prepareCount := it1.prepareCount + 1, effectVisible := false } =
                    eraseRP { it2 with prepareCount := it2.prepareCount + 1, effectVisible := false } := by
                  unfold eraseRP at hf ⊢
                  cases it1; cases it2
                  simp only [MergeItem.mk.injEq] at hf ⊢
                  simp_all
                have hrep := replaceMergeItem_erase s1.items
                  { it1 with prepareCount := it1.prepareCount + 1, effectVisible := false }
                rw [hupd, h, ← replaceMergeItem_erase] at hrep
                simp only [Option.bind_eq_bind, Option.bind_some, h1, h2]
                by_cases hone : (it2.prepareCount == 1) = true
                · have hone1 : (it1.prepareCount == 1) = true := by rw [hpc]; exact hone
                  rw [ite_eq_left hone1, ite_eq_left hone]
                  cases hq1 : replaceMergeItem s1.items
                      { it1 with prepareCount := it1.prepareCount + 1, effectVisible := false } with
                  | none =>
                      cases hq2 : replaceMergeItem s2.items
                          { it2 with prepareCount := it2.prepareCount + 1, effectVisible := false } with
                      | none => rfl
                      | some _ => rw [hq1, hq2] at hrep; cases hrep
                  | some q1 =>
                      cases hq2 : replaceMergeItem s2.items
                          { it2 with prepareCount := it2.prepareCount + 1, effectVisible := false } with
                      | none => rw [hq1, hq2] at hrep; cases hrep
                      | some q2 =>
                          rw [hq1, hq2] at hrep
                          simp only [Option.map_some, Option.some.injEq] at hrep
                          simp [hrep]
                · have hone1 : ¬ (it1.prepareCount == 1) = true := by rw [hpc]; exact hone
                  rw [ite_eq_right hone1, ite_eq_right hone]

/-! ## Removing old tombstones from a state where every record is present -/

theorem sig_zero (T : List EventId) (L : MergeItems) : sig T L 0 = 0 := by
  simp [sig, dropIds]

theorem applyNewInsertion_dropAll (T : List EventId) (s m : MergeState) (id : EventId) (i : Nat)
    (v : Char) (hc : ∀ x ∈ s.items, x.prepareCount ≠ 0)
    (hT : ∀ x ∈ s.items, x.id ∈ T → visibleInPrepare x = false) (hid : id ∉ T)
    (h : applyNewInsertion s id i v = some m) :
    ∃ m', applyNewInsertion (dropState T s) id i v = some m' ∧
      eraseRPs m'.items = dropIds T (eraseRPs m.items) := by
  obtain ⟨g, hgap, hitems, _⟩ := applyNewInsertion_record s m id i v h
  have hgl := (prepareGapIndex_spec _ _ _ hgap).1
  have hnf : (findMergeItem s.items id).isSome = false := by
    rw [applyNewInsertion_eq] at h
    cases hf : (findMergeItem s.items id).isSome
    · rfl
    · rw [hf] at h; cases h
  let L := s.items
  have hcD : ∀ x ∈ dropIds T L, x.prepareCount ≠ 0 := fun x hx => hc x (List.mem_filter.mp hx).1
  have hgapD : prepareGapIndex (dropIds T L) i = some (sig T L g) := by
    rw [prepareGapIndex_dropIds T L hT, hgap]; rfl
  have hsigl : sig T L g ≤ (dropIds T L).length := by
    rw [← sig_length]; exact sig_mono T L _ _ hgl
  -- the new records agree up to `rightParent`
  have horig : (insertOrigins (dropIds T L) (sig T L g)).1 = (insertOrigins L g).1 := by
    unfold insertOrigins
    by_cases hg0 : g = 0
    · subst hg0; rw [sig_zero]; rfl
    · obtain ⟨y, hy, hvis⟩ := gap_left_visible L i g hgap hg0
      have hyT : y.id ∉ T := by
        intro hm; rw [hT y (List.mem_of_getElem? hy) hm] at hvis; cases hvis
      have hy' : L[g - 1]? = some y := hy
      have hs := sig_succ_keep T L (g - 1) y hy' hyT
      rw [show g - 1 + 1 = g by omega] at hs
      have hyD := getElem_dropIds T L (g - 1) y hy' hyT
      have hne : (sig T L g == 0) = false := by rw [hs]; simp
      have hne' : (g == 0) = false := by simp [hg0]
      simp only [hne, hne', Bool.false_eq_true, ite_false]
      rw [hs, show sig T L (g - 1) + 1 - 1 = sig T L (g - 1) by omega, hyD, hy']
  have hrec : eraseRP (newRecord (dropIds T L) id v (sig T L g)) = eraseRP (newRecord L id v g) := by
    unfold eraseRP newRecord; rw [horig]
  let nD := newRecord (dropIds T L) id v (sig T L g)
  refine ⟨{ items := (dropIds T L).insertIdx (sig T L g) nD, deletions := s.deletions }, ?_, ?_⟩
  · rw [applyNewInsertion_eq]
    show (if (findMergeItem (dropIds T L) id).isSome then none else _) = _
    rw [findMergeItem_dropIds T L id hid, hnf]
    simp only [Bool.false_eq_true, ite_false]
    show Option.map _ (prepareGapIndex (dropIds T L) i) = _
    rw [hgapD]
    simp only [Option.map_some]
    show some ({ items := (dropIds T L).insertIdx (scanInsertionGap (dropIds T L) nD (sig T L g)) nD, deletions := s.deletions } : MergeState) = _
    rw [scan_trivial _ _ _ hcD]
  · show eraseRPs ((dropIds T L).insertIdx (sig T L g) nD) = dropIds T (eraseRPs m.items)
    rw [hitems, scan_trivial _ _ _ hc]
    unfold eraseRPs
    rw [map_insertIdx' _ _ _ _ hsigl, map_insertIdx' _ _ _ _ hgl]
    unfold dropIds
    rw [filter_insertIdx _ _ _ _ (by
      have : T.contains id = false := by
        cases hh : T.contains id
        · rfl
        · exact absurd (mem_of_contains hh) hid
      simp [eraseRP, newRecord, this]) (by simpa using hgl)]
    have h1 : (s.items.map eraseRP).filter (fun x => !T.contains x.id) =
        (s.items.filter (fun x => !T.contains x.id)).map eraseRP := by
      rw [List.filter_map]; rfl
    have h2 : (((s.items.map eraseRP).take g).filter (fun x => !T.contains x.id)).length = sig T L g := by
      rw [← List.map_take, List.filter_map, List.length_map]; rfl
    rw [h1, h2]
    show ((dropIds T L).map eraseRP).insertIdx (sig T L g) (eraseRP nD) = _
    rw [hrec]; rfl

/-! ## Prepare is the identity in a sequential continuation -/

theorem changePrepareVersion_id (s : MergeState) (applied : EventGraph) (old new : List EventId)
    (h : ∀ x ∈ applied, old.contains x.id = true ∧ new.contains x.id = true) :
    changePrepareVersion s applied old new = some s := by
  have hr : eventsToRetreat applied old new = [] := by
    unfold eventsToRetreat
    rw [List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
    intro x hx; rw [(h x hx).2]; simp
  have ha : eventsToAdvance applied old new = [] := by
    unfold eventsToAdvance
    rw [List.filter_eq_nil_iff]
    intro x hx; rw [(h x hx).1]; simp
  unfold changePrepareVersion
  rw [hr, ha]; rfl

theorem prepareForEvent_id (s : MergeState) (G applied : EventGraph) (old : List EventId) (e : Event)
    (h : ∀ x ∈ applied, old.contains x.id = true ∧ (parentVersionIds G e).contains x.id = true) :
    prepareForEvent s G applied old e =
      if (parentVersionIds G e).all (fun id => applied.any (fun f => f.id == id)) then some s
      else none := by
  unfold prepareForEvent
  simp only
  split
  · exact changePrepareVersion_id s applied old _ h
  · rfl

/-! ## One step of the simulation -/

/-- The cleared context agrees with the basic one up to `rightParent`, after
    removing the old tombstones `T`; its deletion log only names applied events. -/
def SeqRel (T : List EventId) (b c : ReplayContext) : Prop :=
  c.applied = b.applied ∧ c.prepareVersion = b.prepareVersion ∧
    eraseRPs c.merge.items = dropIds T (eraseRPs b.merge.items) ∧
    ∀ r ∈ c.merge.deletions, r.deletionId ∈ b.applied.map Event.id

section
variable {T : List EventId} {D0 : List RecordedDeletion}

theorem seq_step (G : EventGraph) (hvalid : StructurallyValid G) (sch : EventGraph)
    (hsch : topologicalEvents G = some sch) (k i : Nat) (hki : k ≤ i) (e : Event)
    (he : sch[i]? = some e) (b b' c : ReplayContext)
    (hb : (sch.take i).foldlM (replayOneEvent G) emptyReplayContext = some b)
    (hstep : replayOneEvent G b e = some b')
    (hF : PreFacts (sch.take k) [] T D0) (hI : PostInv (sch.take k) [] T D0 b)
    (hcov : ∀ x ∈ b.applied, x.id ∈ b.prepareVersion)
    (hseq : ∀ x ∈ (sch.take i).map Event.id, x ∈ parentVersionIds G e)
    (hrel : SeqRel T b c) :
    ∃ c', replayOneEvent G c e = some c' ∧ SeqRel T b' c' := by
  have ht := topoOrder_of_schedule G sch hsch
  have hlt : i < sch.length := by
    rcases Nat.lt_or_ge i sch.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  have he' : sch[i] = e := by rw [List.getElem?_eq_getElem hlt] at he; exact Option.some.inj he
  have hd : sch.drop i = e :: sch.drop (i + 1) := by rw [List.drop_eq_getElem_cons hlt, he']
  have hsplit : sch = sch.take i ++ e :: sch.drop (i + 1) := by rw [← hd, List.take_append_drop]
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G sch hvalid ht (sch.take i) [] (e :: sch.drop (i + 1))
    emptyReplayContext b (by rw [List.nil_append]; exact hsplit) rfl (walkInvariant_empty G)
    effectInv_empty hb
  simp only [List.nil_append] at happ
  have hprov : ∀ x ∈ b.merge.items, x.id ∈ (sch.take i).map Event.id := by
    intro x hx
    obtain ⟨f, hf, hfid, _⟩ := hinv.pctx.prov x hx
    rw [happ] at hf
    exact List.mem_map.mpr ⟨f, hf, hfid⟩
  have hcov2 : ∀ x ∈ b.applied, b.prepareVersion.contains x.id = true ∧
      (parentVersionIds G e).contains x.id = true := by
    intro x hx
    refine ⟨contains_of_mem (hcov x hx), contains_of_mem (hseq _ ?_)⟩
    rw [← happ]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hwp := walk_prepare_exists G sch (sch.take i) (sch.drop (i + 1)) e b hvalid ht hsplit hb
  rw [prepareForEvent_id _ _ _ _ _ hcov2] at hwp
  have hchk : (parentVersionIds G e).all (fun id => b.applied.any (fun f => f.id == id)) = true := by
    by_cases h : (parentVersionIds G e).all (fun id => b.applied.any (fun f => f.id == id)) = true
    · exact h
    · rw [ite_eq_right h] at hwp; cases hwp
  rw [ite_eq_left hchk] at hwp
  have hbm : b.merge = stepState G b e := Option.some.inj hwp
  obtain ⟨p, m, hp, hm, hout⟩ := (replayOneEvent_iff_witness G b b' e).mp hstep
  rw [prepareForEvent_id _ _ _ _ _ hcov2, ite_eq_left hchk] at hp
  cases hp
  have htk : sch.take k = (sch.take i).take k := by rw [List.take_take, Nat.min_eq_left hki]
  have hfut : ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e := by
    intro x hx
    apply hseq
    rw [htk] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y, List.mem_of_mem_take hy, rfl⟩
  have hcount : ∀ x ∈ b.merge.items, x.prepareCount ≠ 0 := by
    intro x hx
    have hx' : x ∈ (stepState G b e).items := by rw [← hbm]; exact hx
    obtain ⟨x', hx'', hid, _, _, hc⟩ := mem_normalize _ _ _ x hx'
    rw [hc]
    unfold expectedCountOf
    rw [contains_of_mem (hseq _ (hprov x' hx''))]
    simp
  have hTvis : ∀ x ∈ b.merge.items, x.id ∈ T → visibleInPrepare x = false := by
    intro x hx hxT
    have hx' : x ∈ (stepState G b e).items := by rw [← hbm]; exact hx
    have := tomb_count hF b hI e hfut x hx' hxT
    unfold visibleInPrepare
    cases hq : (x.prepareCount == 1)
    · rfl
    · rw [beq_iff_eq] at hq; omega
  have hfresh : e.id ∉ (sch.take i).map Event.id := by
    intro hm'
    have hnd := ht.nodup
    rw [hsplit, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 e.id hm' e.id (List.mem_cons_self ..) rfl
  have hTnot : e.id ∉ T := by
    intro hT
    apply hfresh
    have := hF.Tpre _ hT
    rw [htk] at this
    obtain ⟨y, hy, hyid⟩ := List.mem_map.mp this
    exact List.mem_map.mpr ⟨y, List.mem_of_mem_take hy, hyid⟩
  obtain ⟨hca, hcpv, hce, hcd⟩ := hrel
  have hpc : prepareForEvent c.merge G c.applied c.prepareVersion e = some c.merge := by
    rw [hca, hcpv, prepareForEvent_id _ _ _ _ _ hcov2, ite_eq_left hchk]
  have hEc : eraseRPs c.merge.items = eraseRPs (dropState T b.merge).items := by
    rw [hce]; exact eraseRPs_dropIds _ _
  have hcountD : ∀ x ∈ (dropState T b.merge).items, x.prepareCount ≠ 0 :=
    fun x hx => hcount x (List.mem_filter.mp hx).1
  have hcountC := counts_of_erase _ _ hEc.symm hcountD
  subst hout
  cases hop : e.op with
  | insert pos ch =>
      have hm' : applyNewInsertion b.merge e.id pos ch = some m := by
        simpa [applyNewEvent, hop] using hm
      obtain ⟨mD, hmD, hEmD⟩ := applyNewInsertion_dropAll T b.merge m e.id pos ch hcount hTvis hTnot hm'
      have hcg := applyNewInsertion_congr c.merge (dropState T b.merge) hEc hcountC e.id pos ch
      rw [hmD] at hcg
      cases hmc : applyNewInsertion c.merge e.id pos ch with
      | none => rw [hmc] at hcg; cases hcg
      | some mc =>
          rw [hmc] at hcg
          simp only [Option.map_some, Option.some.injEq] at hcg
          refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
            (replayOneEvent_iff_witness G c _ e).mpr ⟨c.merge, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
            by simp [hca], rfl, hcg.trans hEmD, ?_⟩
          obtain ⟨_, _, _, hdels⟩ := applyNewInsertion_record _ _ _ _ _ hmc
          intro r hr
          rw [hdels] at hr
          rw [List.map_append]
          exact List.mem_append_left _ (hcd r hr)
  | delete j =>
      have hm' : applyNewDeletion b.merge e.id j = some m := by
        simpa [applyNewEvent, hop] using hm
      have hmD := applyNewDeletion_dropState T b.merge e.id j hTvis
      rw [hm'] at hmD
      have hdupc : (recordedDeletionTarget c.merge e.id).isSome = false := by
        unfold recordedDeletionTarget
        cases hf : c.merge.deletions.find? (fun d => d.deletionId == e.id) with
        | none => rfl
        | some r =>
            exfalso
            have hp := List.find?_some hf
            have hr := List.mem_of_find?_eq_some hf
            have hrid : r.deletionId = e.id := (eid_beq_iff _ _).mp hp
            apply hfresh
            rw [← happ, ← hrid]; exact hcd r hr
      have hdupD : (recordedDeletionTarget (dropState T b.merge) e.id).isSome = false := by
        show (recordedDeletionTarget b.merge e.id).isSome = false
        cases hh : (recordedDeletionTarget b.merge e.id).isSome
        · rfl
        · unfold applyNewDeletion at hm'; rw [hh] at hm'; cases hm'
      have hcg := applyNewDeletion_congr c.merge (dropState T b.merge) hEc e.id
        (hdupc.trans hdupD.symm) j
      rw [hmD] at hcg
      cases hmc : applyNewDeletion c.merge e.id j with
      | none => rw [hmc] at hcg; cases hcg
      | some mc =>
          rw [hmc] at hcg
          simp only [Option.map_some, Option.some.injEq] at hcg
          refine ⟨{ merge := mc, applied := c.applied ++ [e], prepareVersion := e.id :: parentVersionIds G e },
            (replayOneEvent_iff_witness G c _ e).mpr ⟨c.merge, mc, hpc, by simp [applyNewEvent, hop, hmc], rfl⟩,
            by simp [hca], rfl, ?_, ?_⟩
          · rw [hcg]; exact (eraseRPs_dropIds _ _).symm
          · obtain ⟨_, _, _, _, hdels⟩ := applyNewDeletion_shape _ _ e.id j hmc
            intro r hr
            rw [hdels] at hr
            rw [List.map_append]
            rcases List.mem_cons.mp hr with rfl | hr
            · exact List.mem_append_right _ (by simp)
            · exact List.mem_append_left _ (hcd r hr)

end

theorem eq_of_mem_nodup_ids (L : MergeItems) (h : (L.map MergeItem.id).Nodup) (x y : MergeItem)
    (hx : x ∈ L) (hy : y ∈ L) (hid : x.id = y.id) : x = y := by
  induction L with
  | nil => cases hx
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (by rw [hid]; exact List.mem_map.mpr ⟨y, hy', rfl⟩) h.1
      · exact absurd (by rw [← hid]; exact List.mem_map.mpr ⟨x, hx', rfl⟩) h.1
      · exact ih h.2 hx' hy'

theorem effect_eraseRPs (L : MergeItems) : effectTaggedDocument (eraseRPs L) = effectTaggedDocument L := by
  unfold effectTaggedDocument eraseRPs
  rw [List.filter_map, List.map_map]; rfl

/-! ## Clearing and the visible document

Two facts used by every full-clearing proof: clearing removes exactly the
tombstones (by ID), and a record list that agrees with the basic one up to
`rightParent` after removing invisible records has the same document. -/

/-- With unique IDs, keeping the visible records is removing the tombstones' IDs. -/
theorem filter_visible_eq_dropIds (L : MergeItems) (hnd : (L.map MergeItem.id).Nodup) :
    L.filter (·.effectVisible) = dropIds ((L.filter (fun x => !x.effectVisible)).map MergeItem.id) L := by
  unfold dropIds
  apply List.filter_congr
  intro x hx
  cases hv : x.effectVisible
  · have : ((L.filter (fun x => !x.effectVisible)).map MergeItem.id).contains x.id = true :=
      contains_of_mem (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hv]⟩, rfl⟩)
    simp [this]
  · cases hT : ((L.filter (fun x => !x.effectVisible)).map MergeItem.id).contains x.id
    · rfl
    · exfalso
      obtain ⟨y, hy, hyid⟩ := List.mem_map.mp (mem_of_contains hT)
      obtain ⟨hyL, hyv⟩ := List.mem_filter.mp hy
      have := eq_of_mem_nodup_ids _ hnd y x hyL hx hyid
      subst this
      simp [hv] at hyv

/-- **The document survives removing invisible records, up to `rightParent`.** -/
theorem effect_of_cleared (T : List EventId) (b c : MergeItems)
    (hE : eraseRPs c = eraseRPs (dropIds T b)) (hinv : ∀ y ∈ b, y.id ∈ T → y.effectVisible = false) :
    effectTaggedDocument c = effectTaggedDocument b := by
  rw [← effect_eraseRPs c, hE, effect_eraseRPs, effect_dropIds T b hinv]

/-! ## The whole continuation -/

section
variable {G sch : EventGraph} {k : Nat} {T : List EventId} {D0 : List RecordedDeletion}

/-- **One step of the sequential simulation**, with the basic-side facts
    carried by `PostCritical`. In a sequential continuation the prepare
    version covers every applied event (`hcov`), which is preserved. -/
theorem seq_sim_step
    (hseq : ∀ i, k ≤ i → ∀ e, sch[i]? = some e →
      ∀ x ∈ (sch.take i).map Event.id, x ∈ parentVersionIds G e)
    {i : Nat} {b b' c : ReplayContext} {e : Event} (he : sch[i]? = some e)
    (hP : PostCritical G sch k [] T D0 i b) (hcov : ∀ x ∈ b.applied, x.id ∈ b.prepareVersion)
    (hrel : SeqRel T b c) (hstep : replayOneEvent G b e = some b') :
    ∃ c', replayOneEvent G c e = some c' ∧
      (PostCritical G sch k [] T D0 (i + 1) b' ∧
        (∀ x ∈ b'.applied, x.id ∈ b'.prepareVersion) ∧ SeqRel T b' c') := by
  have hseqi := hseq i hP.le e he
  obtain ⟨c', hc', hrel'⟩ := seq_step G hP.valid sch hP.sched k i hP.le e he b b' c hP.replay hstep
    hP.facts hP.inv hcov hseqi hrel
  refine ⟨c', hc', hP.step he hstep, ?_, hrel'⟩
  obtain ⟨_, _, _, _, hout⟩ := (replayOneEvent_iff_witness G b b' e).mp hstep
  rw [hout]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨_, _, happ⟩ := walk_prefix_invariants G sch hP.valid hP.topo (sch.take i) []
      (sch.drop i) emptyReplayContext b (by rw [List.nil_append, List.take_append_drop]) rfl
      (walkInvariant_empty G) effectInv_empty hP.replay
    simp only [List.nil_append] at happ
    apply List.mem_cons_of_mem
    apply hseqi
    rw [← happ]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · simp at hx; subst hx; exact List.mem_cons_self ..

end

/-! ## Main theorem -/

/-- **Full tombstone clearing in a sequential continuation preserves the
    document.** Suppose that after the first `k` scheduled events the prepare
    version contains all of them (`hbase`), and every later event's parent
    version contains every earlier scheduled event (`hseq`). Then, whenever the
    basic replay succeeds, the tombstone-clearing replay `replayClearedAt G k`
    succeeds with the same visible tagged document. -/
theorem cleared_document_eq_sequential (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat)
    (hbase : ∀ c, (sch.take k).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ c.prepareVersion)
    (hseq : ∀ i, k ≤ i → ∀ e, sch[i]? = some e →
      ∀ x ∈ (sch.take i).map Event.id, x ∈ parentVersionIds G e)
    (s : MergeState) (hs : replayEgWalkerState G = some s) :
    ∃ s', replayClearedAt G k = some s' ∧ effectTaggedDocument s'.items = effectTaggedDocument s.items := by
  have ht := topoOrder_of_schedule G sch hsch
  -- a sequential continuation has the critical prefix in every causal past
  have hfut : ∀ j, k ≤ j → ∀ e, sch[j]? = some e →
      ∀ x ∈ (sch.take k).map Event.id, x ∈ parentVersionIds G e := by
    intro j hkj e he x hx
    apply hseq j hkj e he
    rw [show sch.take k = (sch.take j).take k by rw [List.take_take, Nat.min_eq_left hkj]] at hx
    exact ((List.take_sublist _ _).map Event.id).subset hx
  rw [replayClearedAt_eq hsch]
  apply two_phase_forward hsch k clearCtx (fun s => effectTaggedDocument s.items) _ s hs
  intro c0 bF hc0 hbF
  have hP0 := postCritical_setup_nil hvalid hsch k c0 hc0 (hbase c0 hc0) hfut
  obtain ⟨hinv, _, happ⟩ := walk_prefix_invariants G sch hvalid ht (sch.take k) [] (sch.drop k)
    emptyReplayContext c0 (by rw [List.nil_append, List.take_append_drop]) rfl
    (walkInvariant_empty G) effectInv_empty hc0
  simp only [List.nil_append] at happ
  have hnd : (c0.merge.items.map MergeItem.id).Nodup :=
    unique_merge_ids_fold G (sch.take k) emptyReplayContext c0 empty_unique_merge_ids hc0
  -- at the clearing point: clearing removes exactly the tombstones
  have hrel0 : SeqRel (oldTombs c0) c0 (clearCtx c0) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show eraseRPs (c0.merge.items.filter (·.effectVisible)) = dropIds (oldTombs c0) (eraseRPs c0.merge.items)
      rw [eraseRPs_dropIds, filter_visible_eq_dropIds _ hnd]; rfl
    · intro r hr
      obtain ⟨d, hd, hdid, _⟩ := hinv.causal r (List.mem_filter.mp hr).1
      exact List.mem_map.mpr ⟨d, hd, hdid⟩
  have hcov0 : ∀ x ∈ c0.applied, x.id ∈ c0.prepareVersion := by
    intro x hx; apply hbase c0 hc0; rw [← happ]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨cF, hcF, hPF, -, hrelF⟩ := forward sch (fun _ => replayOneEvent G) (fun _ => replayOneEvent G)
    (fun i b c => PostCritical G sch k [] (oldTombs c0) c0.merge.deletions i b ∧
      (∀ x ∈ b.applied, x.id ∈ b.prepareVersion) ∧ SeqRel (oldTombs c0) b c)
    (fun _ _ _ _ _ he h hstep => seq_sim_step hseq he h.1 h.2.1 h.2.2 hstep)
    (sch.drop k) k c0 (clearCtx c0) rfl ⟨hP0, hcov0, hrel0⟩ bF (by rw [ifold_const]; exact hbF)
  rw [ifold_const] at hcF
  refine ⟨cF, hcF, (effect_of_cleared (oldTombs c0) _ _ ?_ hPF.invisible).symm⟩
  rw [← eraseRPs_dropIds]; exact hrelF.2.2.1

/-! ## An executable test of the hypothesis -/

/-- From scheduled index `j` on, every event's parent version contains every
    earlier scheduled event. -/
def sequentialFrom (G sch : EventGraph) (j : Nat) : Bool :=
  (List.range sch.length).all (fun i => decide (i < j) ||
    match sch[i]? with
    | some e => (sch.take i).all (fun x => (parentVersionIds G e).contains x.id)
    | none => true)

theorem sequentialFrom_spec (G sch : EventGraph) (j : Nat) (h : sequentialFrom G sch j = true) :
    ∀ i, j ≤ i → ∀ e, sch[i]? = some e → ∀ x ∈ (sch.take i).map Event.id, x ∈ parentVersionIds G e := by
  intro i hji e he x hx
  have hlt : i < sch.length := by
    rcases Nat.lt_or_ge i sch.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at he; cases he
  unfold sequentialFrom at h
  have hi := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  have hnot : decide (i < j) = false := by simp; omega
  rw [hnot, Bool.false_or, he] at hi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact mem_of_contains (List.all_eq_true.mp hi y hy)

/-- **Corollary with an executable hypothesis.** If the schedule is
    sequential from index `k - 1` on (`sequentialFrom`), clearing all
    tombstones after `k` events preserves the document of every successful
    basic replay. -/
theorem cleared_document_eq_of_sequentialFrom (G : EventGraph) (hvalid : StructurallyValid G)
    (sch : EventGraph) (hsch : topologicalEvents G = some sch) (k : Nat) (hk : 1 ≤ k)
    (hkl : k ≤ sch.length) (hseqB : sequentialFrom G sch (k - 1) = true) (s : MergeState)
    (hs : replayEgWalkerState G = some s) :
    (replayClearedAt G k).map (fun s' => effectTaggedDocument s'.items) =
      some (effectTaggedDocument s.items) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hseqB
  have hseq := sequentialFrom_spec G sch j hseqB
  have hlt : j < sch.length := by omega
  have he : sch[j]? = some sch[j] := List.getElem?_eq_getElem hlt
  have htake : sch.take (j + 1) = sch.take j ++ [sch[j]] := by
    rw [List.take_add_one, he]; simp
  have hbase : ∀ c, (sch.take (j + 1)).foldlM (replayOneEvent G) emptyReplayContext = some c →
      ∀ x ∈ (sch.take (j + 1)).map Event.id, x ∈ c.prepareVersion := by
    intro c hc x hx
    rw [htake, List.foldlM_append] at hc
    cases hc0 : (sch.take j).foldlM (replayOneEvent G) emptyReplayContext with
    | none => rw [hc0] at hc; cases hc
    | some c0 =>
        rw [hc0] at hc
        simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil] at hc
        cases hstep : replayOneEvent G c0 sch[j] with
        | none => rw [hstep] at hc; cases hc
        | some c1 =>
            rw [hstep] at hc
            simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hc
            subst hc
            obtain ⟨_, _, _, _, hout⟩ := (replayOneEvent_iff_witness G c0 c1 _).mp hstep
            rw [hout]
            rw [htake, List.map_append] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact List.mem_cons_of_mem _ (hseq j (Nat.le_refl _) _ he x hx)
            · simp at hx; subst hx; exact List.mem_cons_self ..
  obtain ⟨s', hs', hdoc⟩ := cleared_document_eq_sequential G hvalid sch hsch (j + 1) hbase
    (fun i hi => hseq i (by omega)) s hs
  rw [hs']; simp [hdoc]

/-- Non-vacuity: `tombExample` (where the cleared and basic *states* differ,
    `tomb_states_differ`) satisfies the hypothesis at `k = 3`. -/
theorem tombExample_sequentialFrom :
    (topologicalEvents tombExample).map (fun sch => sequentialFrom tombExample sch 2) = some true := by
  decide

end EgWalker
