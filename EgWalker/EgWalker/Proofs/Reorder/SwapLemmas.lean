import EgWalker.Proofs.Reorder.ScheduleIndependence

/-!
# Schedule independence, part 2: list algebra for swapping adjacent events

Helper facts about normalization (count reset), effect-flag updates, and the
executable insertion/deletion computations.
* Normalization is idempotent, commutes with flag updates and insertion, and
  ignores deletion records outside the target version.
* The deletion target depends only on record IDs and counts.
* The whole insertion computation is insensitive to effect flags.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- Mark the record with ID `t` as deleted in the effect version. -/
def setEff (t : EventId) (x : MergeItem) : MergeItem :=
  if x.id == t then { x with effectVisible := false } else x

theorem setEff_id (t : EventId) (x : MergeItem) : (setEff t x).id = x.id := by
  unfold setEff; split <;> rfl
theorem setEff_count (t : EventId) (x : MergeItem) :
    (setEff t x).prepareCount = x.prepareCount := by
  unfold setEff; split <;> rfl
theorem setEff_originLeft (t : EventId) (x : MergeItem) :
    (setEff t x).originLeft = x.originLeft := by
  unfold setEff; split <;> rfl
theorem setEff_rightParent (t : EventId) (x : MergeItem) :
    (setEff t x).rightParent = x.rightParent := by
  unfold setEff; split <;> rfl
theorem setEff_fix (t : EventId) (x : MergeItem) (h : x.id ≠ t) : setEff t x = x := by
  unfold setEff
  have : (x.id == t) = false := by rw [beq_eq_decide_eid]; simp [h]
  rw [this]; rfl

/-! ## Normalization algebra -/

theorem normalize_normalize (l : MergeItems) (D D' : List RecordedDeletion) (V V' : List EventId) :
    normalizeItems (normalizeItems l D V) D' V' = normalizeItems l D' V' := by
  unfold normalizeItems; rw [List.map_map]; rfl

theorem normalize_setEff (l : MergeItems) (D : List RecordedDeletion) (V : List EventId)
    (t : EventId) :
    normalizeItems (l.map (setEff t)) D V = (normalizeItems l D V).map (setEff t) := by
  unfold normalizeItems
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, setEff_id]
  unfold setEff
  split <;> rfl

theorem expectedCountOf_cons_irrelevant (r : RecordedDeletion) (D : List RecordedDeletion)
    (V : List EventId) (id : EventId) (h : V.contains r.deletionId = false) :
    expectedCountOf (r :: D) V id = expectedCountOf D V id := by
  unfold expectedCountOf
  rw [List.filter_cons, h]
  simp

theorem normalize_cons_irrelevant (l : MergeItems) (r : RecordedDeletion)
    (D : List RecordedDeletion) (V : List EventId) (h : V.contains r.deletionId = false) :
    normalizeItems l (r :: D) V = normalizeItems l D V := by
  unfold normalizeItems
  apply List.map_congr_left
  intro x _
  rw [expectedCountOf_cons_irrelevant r D V x.id h]

theorem normalize_insertIdx (l : MergeItems) (D : List RecordedDeletion) (V : List EventId)
    (n : Nat) (x : MergeItem) :
    normalizeItems (l.insertIdx n x) D V =
      (normalizeItems l D V).insertIdx n { x with prepareCount := expectedCountOf D V x.id } := by
  unfold normalizeItems; rw [map_insertIdx]

/-! ## The deletion target depends only on IDs and counts -/

theorem insertionAtPrepareIndex_map (l : MergeItems) (f : MergeItem → MergeItem)
    (hid : ∀ x, (f x).id = x.id) (hc : ∀ x, (f x).prepareCount = x.prepareCount) (i : Nat) :
    insertionAtPrepareIndex (l.map f) i = insertionAtPrepareIndex l i := by
  unfold insertionAtPrepareIndex
  have hfilt : (l.map f).filter visibleInPrepare = (l.filter visibleInPrepare).map f := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [Function.comp, visibleInPrepare, hc]
  rw [hfilt, List.getElem?_map]
  cases (l.filter visibleInPrepare)[i]? <;> simp [hid]

theorem insertionAtPrepareIndex_insert_invisible (l : MergeItems) (n : Nat) (x : MergeItem)
    (hx : visibleInPrepare x = false) (hn : n ≤ l.length) (i : Nat) :
    insertionAtPrepareIndex (l.insertIdx n x) i = insertionAtPrepareIndex l i := by
  unfold insertionAtPrepareIndex
  rw [insertIdx_take_drop _ _ _ hn, List.filter_append, List.filter_cons, hx]
  simp only [Bool.false_eq_true, ite_false]
  rw [← List.filter_append, List.take_append_drop]

/-! ## The insertion computation ignores effect flags -/

theorem recordIndexOfId_setEff (l : MergeItems) (t id : EventId) :
    recordIndexOfId (l.map (setEff t)) id = recordIndexOfId l id := by
  unfold recordIndexOfId
  rw [List.length_map]
  congr 1
  funext i
  rw [getElem?_map_eq]
  cases l[i]? <;> simp [setEff_id]

theorem scan_loop_setEff (l : MergeItems) (t : EventId) (n : MergeItem) (left right : Nat) :
    ∀ fuel scanIndex destination scanning,
      scanInsertionGap.loop (l.map (setEff t)) n left right fuel scanIndex destination scanning =
        scanInsertionGap.loop l n left right fuel scanIndex destination scanning := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f ih =>
      intro scanIndex destination scanning
      simp only [scanInsertionGap.loop]
      rw [getElem?_map_eq]
      cases hget : l[scanIndex]? with
      | none => rfl
      | some other =>
          simp only [Option.map_some, setEff_count, setEff_originLeft, setEff_rightParent,
            setEff_id]
          unfold leftAnchorPosition rightAnchorPosition
          simp only [recordIndexOfId_setEff, List.length_map, ih]

theorem scanInsertionGap_setEff (l : MergeItems) (t : EventId) (n : MergeItem) (start : Nat) :
    scanInsertionGap (l.map (setEff t)) n start = scanInsertionGap l n start := by
  unfold scanInsertionGap
  simp only [List.length_map]
  unfold leftAnchorPosition rightAnchorPosition
  simp only [recordIndexOfId_setEff, List.length_map]
  exact scan_loop_setEff l t n _ _ _ _ _ _

theorem visIdx_setEff (l : MergeItems) (t : EventId) : visIdx (l.map (setEff t)) = visIdx l := by
  unfold visIdx
  rw [List.length_map]
  congr 1
  funext i
  rw [getElem?_map_eq]
  cases l[i]? <;> simp [visibleInPrepare, setEff_count]

theorem prepareGapIndex_setEff (l : MergeItems) (t : EventId) (i : Nat) :
    prepareGapIndex (l.map (setEff t)) i = prepareGapIndex l i := by
  unfold prepareGapIndex
  have hfilt : ((l.map (setEff t)).filter visibleInPrepare).length =
      (l.filter visibleInPrepare).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [Function.comp, visibleInPrepare, setEff_count]
  rw [hfilt]
  have hrec : recordIndexAtPrepareIndex (l.map (setEff t)) (i - 1) =
      recordIndexAtPrepareIndex l (i - 1) := by
    show (visIdx (l.map (setEff t)))[i - 1]? = (visIdx l)[i - 1]?
    rw [visIdx_setEff]
  rw [hrec]

theorem insertionRightParent_setEff (l : MergeItems) (t : EventId) (start : Nat)
    (left : Option EventId) :
    insertionRightParent (l.map (setEff t)) start left = insertionRightParent l start left := by
  unfold insertionRightParent firstPresentAfter
  rw [← List.map_drop, List.find?_map]
  have : ((fun item => decide (item.prepareCount > 0)) ∘ setEff t) =
      (fun item => decide (item.prepareCount > 0)) := by
    funext x; simp [Function.comp, setEff_count]
  rw [this]
  cases (l.drop start).find? (fun item => decide (item.prepareCount > 0)) <;>
    simp [setEff_originLeft, setEff_id]

theorem findMergeItem_setEff_isSome (l : MergeItems) (t id : EventId) :
    (findMergeItem (l.map (setEff t)) id).isSome = (findMergeItem l id).isSome := by
  unfold findMergeItem
  rw [List.find?_map]
  have : ((fun item => item.id == id) ∘ setEff t) = (fun item => item.id == id) := by
    funext x; simp [Function.comp, setEff_id]
  rw [this]
  cases l.find? (fun item => item.id == id) <;> rfl

/-- Inserting into flag-updated records = flag-updating the inserted records. -/
theorem applyNewInsertion_setEff (s : MergeState) (t id : EventId) (idx : Nat) (v : Char)
    (hfresh : id ≠ t) :
    applyNewInsertion { s with items := s.items.map (setEff t) } id idx v =
      (applyNewInsertion s id idx v).map (fun r => { r with items := r.items.map (setEff t) }) := by
  unfold applyNewInsertion
  simp only [findMergeItem_setEff_isSome, prepareGapIndex_setEff]
  cases (findMergeItem s.items id).isSome
  · simp only [Bool.false_eq_true, ite_false]
    cases prepareGapIndex s.items idx with
    | none => rfl
    | some gap =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
        have hleft : ((s.items.map (setEff t))[gap - 1]?).map MergeItem.id =
            (s.items[gap - 1]?).map MergeItem.id := by
          rw [getElem?_map_eq, Option.map_map]
          cases s.items[gap - 1]? <;> simp [setEff_id]
        simp only [hleft, insertionRightParent_setEff, scanInsertionGap_setEff]
        congr 2
        rw [map_insertIdx]
        congr 1
        exact (setEff_fix t _ hfresh).symm
  · rfl

/-! ## Equations for `applyNewDeletion` -/

theorem find_insertIdx_nomatch (l : MergeItems) (p : Nat) (z : MergeItem) (id : EventId)
    (hz : z.id ≠ id) (hp : p ≤ l.length) :
    (l.insertIdx p z).find? (fun item => item.id == id) = l.find? (fun item => item.id == id) := by
  rw [insertIdx_take_drop _ _ _ hp, List.find?_append, List.find?_cons]
  have : (z.id == id) = false := by rw [beq_eq_decide_eid]; simp [hz]
  rw [this]
  simp only
  rw [← List.find?_append, List.take_append_drop]

/-- E3: a deletion ignores an inserted, prepare-invisible, unrelated record. -/
theorem applyNewDeletion_insert_invisible (s : MergeState) (p : Nat) (z : MergeItem)
    (d : EventId) (j : Nat) (hz : visibleInPrepare z = false) (hp : p ≤ s.items.length)
    (hzfresh : ∀ x ∈ s.items, x.id ≠ z.id) :
    applyNewDeletion { s with items := s.items.insertIdx p z } d j =
      (applyNewDeletion s d j).map (fun r => { r with items := r.items.insertIdx p z }) := by
  have hrd : recordedDeletionTarget ({ s with items := s.items.insertIdx p z }) d = recordedDeletionTarget s d := rfl
  unfold applyNewDeletion
  rw [hrd]
  unfold resolveDeletion
  by_cases hb : (recordedDeletionTarget s d).isSome = true
  · simp [hb]
  · have hb' : (recordedDeletionTarget s d).isSome = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false, ite_false]
    simp only [Option.bind_eq_bind]
    rw [insertionAtPrepareIndex_insert_invisible _ _ _ hz hp]
    cases ht : insertionAtPrepareIndex s.items j with
    | none => rfl
    | some t =>
        simp only [Option.bind_some, Option.pure_def]
        -- t is the ID of a record of s
        have htmem : ∃ x ∈ s.items, x.id = t := by
          unfold insertionAtPrepareIndex at ht
          cases hy : (s.items.filter visibleInPrepare)[j]? with
          | none => rw [hy] at ht; cases ht
          | some y =>
              rw [hy] at ht
              simp only [Option.map_some, Option.some.injEq] at ht
              exact ⟨y, (List.mem_filter.mp (List.mem_of_getElem? hy)).1, ht⟩
        obtain ⟨x, hx, hxt⟩ := htmem
        have hzt : z.id ≠ t := fun h => hzfresh x hx (hxt.trans h.symm)
        unfold findMergeItem
        rw [find_insertIdx_nomatch _ _ _ _ hzt hp]
        cases hf : s.items.find? (fun item => item.id == t) with
        | none => rfl
        | some it =>
            simp only [Option.bind_some]
            split
            · have hit : it ∈ s.items := List.mem_of_find?_eq_some hf
              have hitid : it.id = t := (eid_beq_iff _ _).mp (List.find?_some (p := fun item : MergeItem => item.id == t) hf)
              rw [replaceMergeItem_some _ it (insertion_old_item_mem_insertIdx _ _ _ _ hit)
                  ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem) rfl,
                replaceMergeItem_some _ it hit
                  ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem) rfl]
              simp only [Option.bind_some, Option.map_some]
              congr 2
              rw [map_insertIdx]
              have : (z.id == ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem).id) = false := by
                rw [beq_eq_decide_eid]; simp [hitid, hzt]
              simp [this]
            · rfl

theorem find_map_setEff (l : MergeItems) (t id : EventId) :
    (l.map (setEff t)).find? (fun item => item.id == id) =
      (l.find? (fun item => item.id == id)).map (setEff t) := by
  rw [List.find?_map]
  have : ((fun item => item.id == id) ∘ setEff t) = (fun item => item.id == id) := by
    funext x; simp [Function.comp, setEff_id]
  rw [this]

/-- E4: a deletion commutes with an effect-flag update. -/
theorem applyNewDeletion_setEff (s : MergeState) (t d : EventId) (j : Nat) :
    applyNewDeletion { s with items := s.items.map (setEff t) } d j =
      (applyNewDeletion s d j).map (fun r => { r with items := r.items.map (setEff t) }) := by
  have hrd : recordedDeletionTarget ({ s with items := s.items.map (setEff t) }) d = recordedDeletionTarget s d := rfl
  unfold applyNewDeletion
  rw [hrd]
  unfold resolveDeletion
  by_cases hb : (recordedDeletionTarget s d).isSome = true
  · simp [hb]
  · have hb' : (recordedDeletionTarget s d).isSome = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false, ite_false]
    simp only [Option.bind_eq_bind]
    rw [insertionAtPrepareIndex_map _ _ (setEff_id t) (setEff_count t)]
    cases ht : insertionAtPrepareIndex s.items j with
    | none => rfl
    | some u =>
        simp only [Option.bind_some, Option.pure_def]
        unfold findMergeItem
        rw [find_map_setEff]
        cases hf : s.items.find? (fun item => item.id == u) with
        | none => rfl
        | some it =>
            simp only [Option.map_some, Option.bind_some, setEff_count]
            split
            · have hit : it ∈ s.items := List.mem_of_find?_eq_some hf
              rw [replaceMergeItem_some _ (setEff t it) (List.mem_map.mpr ⟨it, hit, rfl⟩)
                  ({ setEff t it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem) rfl,
                replaceMergeItem_some _ it hit
                  ({ it with prepareCount := it.prepareCount + 1, effectVisible := false } : MergeItem) rfl]
              simp only [Option.bind_some, Option.map_some]
              congr 2
              rw [List.map_map, List.map_map]
              apply List.map_congr_left
              intro x _
              simp only [Function.comp, setEff_id]
              cases hb : x.id == it.id
              · simp
              · simp only [ite_true]
                unfold setEff
                cases it.id == t <;> rfl
            · rfl

/-- E5: a deletion depends on the deletion log only through its duplicate check. -/
theorem applyNewDeletion_dels (s : MergeState) (D : List RecordedDeletion) (d : EventId) (j : Nat)
    (hdup : (recordedDeletionTarget { s with deletions := D } d).isSome =
      (recordedDeletionTarget s d).isSome) :
    applyNewDeletion { s with deletions := D } d j =
      (applyNewDeletion s d j).map (fun r => { r with deletions := r.deletions.take 1 ++ D }) := by
  unfold applyNewDeletion
  rw [hdup]
  by_cases hb : (recordedDeletionTarget s d).isSome = true
  · simp [hb]
  · have hb' : (recordedDeletionTarget s d).isSome = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false, ite_false]
    simp only [Option.bind_eq_bind]
    cases resolveDeletion s.items d j with
    | none => rfl
    | some del =>
        simp only [Option.bind_some]
        cases findMergeItem s.items del.targetId with
        | none => rfl
        | some it =>
            simp only [Option.bind_some]
            split
            · cases replaceMergeItem s.items
                ({ it with prepareCount := it.prepareCount + 1, effectVisible := false }) with
              | none => rfl
              | some items => simp
            · rfl

end EgWalker
