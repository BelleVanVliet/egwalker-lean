import EgWalker.Proofs.Fugue.InsertMetadata
import EgWalker.Proofs.Spec.RestrictedSpec

/-!
# B2: the insertion-swap law from a canonical-order law

`CanonicalOrderLaw` says that, in states reached along topological orders of
the same events, the record list is determined by the *multiset* of record
cores. (The cores are all fields but prepare counts, including the metadata
`originLeft`/`rightParent`.) This is what the Fugue-tree traversal invariant
would give: the traversal depends only on the records and their metadata.

`insertionSwapLaw_of_canonical` proves `CanonicalOrderLaw → InsertionSwapLaw`.
In both orders each insertion sees the other's record as prepare-invisible.
So the two orders create identical records (`insertOrigins_invisible`), both
succeed together, and they yield permutations of the same record list.

Consequently `CanonicalOrderLaw → StrongListSpec egWalkerReplayTotal`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- **Canonical record order.** Reachable record lists over the same events
    with permuted cores are equal (in cores). Not proved here; an explicit
    hypothesis. -/
def CanonicalOrderLaw : Prop :=
  ∀ (G s₁ s₂ : EventGraph) (c₁ c₂ : ReplayContext),
    StructurallyValid G → TopoOrder G s₁ → TopoOrder G s₂ → (∀ e, e ∈ s₁ ↔ e ∈ s₂) →
    s₁.foldlM (replayOneEvent G) emptyReplayContext = some c₁ →
    s₂.foldlM (replayOneEvent G) emptyReplayContext = some c₂ →
    (c₁.merge.items.map itemCore).Perm (c₂.merge.items.map itemCore) →
    c₁.merge.items.map itemCore = c₂.merge.items.map itemCore

theorem topo_prefix (G l r : EventGraph) (h : TopoOrder G (l ++ r)) : TopoOrder G l where
  sub := fun e he => h.sub e (List.mem_append_left _ he)
  nodup := by have := h.nodup; rw [List.map_append] at this; exact (List.nodup_append.mp this).1
  parents := fun a e b hs p hp => h.parents a e (b ++ r) (by rw [hs]; simp) p hp

/-- A record with its prepare count reset to 0 (invisible). -/
def invisibleRecord (r : MergeItem) : MergeItem := { r with prepareCount := 0 }

/-- After inserting `x` at `ctx`, the next event `y` sees `x`'s new record as an
    invisible insertion into its own normal-form state. -/
theorem stepState_after_ins (G : EventGraph) (ctx : ReplayContext) (x y : Event) (i : Nat) (v : Char)
    (m : MergeState) (hW : (parentVersionIds G y).contains x.id = false)
    (hm : applyNewInsertion (stepState G ctx x) x.id i v = some m) :
    ∃ gap, prepareGapIndex (stepState G ctx x).items i = some gap ∧
      scanInsertionGap (stepState G ctx x).items (newRecord (stepState G ctx x).items x.id v gap) gap
        ≤ ctx.merge.items.length ∧
      m.deletions = ctx.merge.deletions ∧
      ∀ c' : ReplayContext, c'.merge = m →
        stepState G c' y =
          { stepState G ctx y with
            items := (stepState G ctx y).items.insertIdx
              (scanInsertionGap (stepState G ctx x).items
                (newRecord (stepState G ctx x).items x.id v gap) gap)
              (invisibleRecord (newRecord (stepState G ctx x).items x.id v gap)) } := by
  obtain ⟨gap, hgap, hitems, hdel⟩ := applyNewInsertion_record _ m x.id i v hm
  have hlen : (stepState G ctx x).items.length = ctx.merge.items.length := by
    simp [stepState, normalizeItems]
  refine ⟨gap, hgap, ?_, hdel, ?_⟩
  · rw [← hlen]; exact scanInsertionGap_le _ _ gap (prepareGapIndex_spec _ _ _ hgap).1
  · intro c' hc'
    simp only [stepState]
    rw [hc', hdel, hitems]
    simp only [stepState]
    rw [normalize_insertIdx, normalize_normalize]
    congr 3
    simp [newRecord, expectedCountOf, hW]

theorem core_list_perm (l : MergeItems) (p : Nat) (z : MergeItem) (hp : p ≤ l.length) :
    ((l.insertIdx p z).map itemCore).Perm (itemCore z :: l.map itemCore) := by
  have := (List.perm_insertIdx z l hp).map itemCore
  simpa using this

/-- **`CanonicalOrderLaw → InsertionSwapLaw`.** -/
theorem insertionSwapLaw_of_canonical (hC : CanonicalOrderLaw) : InsertionSwapLaw := by
  intro G pre post a b ctx c₁ hvalid ⟨ia, va, ha⟩ ⟨ib, vb, hb⟩ h₁ h₂ hr h
  have hWba := pv_excludes_later G pre post b a hvalid h₂
  have hWab := pv_excludes_later G pre post a b hvalid h₁
  have hab : a.id ≠ b.id := by
    intro heq
    have hnd := h₁.nodup
    rw [List.map_append, List.map_cons, List.map_cons] at hnd
    have := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at this
    exact this.1 (heq ▸ List.mem_cons_self ..)
  have hlenS : ∀ e, (stepState G ctx e).items.length = ctx.merge.items.length := by
    intro e; simp [stepState, normalizeItems]
  have hcoreL : ∀ e, (stepState G ctx e).items.map itemCore = ctx.merge.items.map itemCore :=
    fun e => core_normalize _ _ _
  -- order a, b
  obtain ⟨cA, hcA, hcAB⟩ := fold_two_inv G ctx a b c₁ h
  have hA := walk_step_forward G _ pre (b :: post) a ctx cA hvalid h₁ rfl hr hcA
  have hrA := fold_append_one G pre a ctx cA hr hcA
  have hBA := walk_step_forward G _ (pre ++ [a]) post b cA c₁ hvalid (by simpa using h₁) rfl hrA hcAB
  have hA' : applyNewInsertion (stepState G ctx a) a.id ia va = some cA.merge := by
    simpa [applyNewEvent, ha] using hA
  obtain ⟨gA, hgA, hposA, hdA, hSA⟩ := stepState_after_ins G ctx a b ia va cA.merge hWba hA'
  let nA := newRecord (stepState G ctx a).items a.id va gA
  let posA := scanInsertionGap (stepState G ctx a).items nA gA
  let zA : MergeItem := invisibleRecord nA
  rw [hSA cA rfl] at hBA
  have hBA' : applyNewInsertion { stepState G ctx b with
      items := (stepState G ctx b).items.insertIdx posA zA } b.id ib vb = some c₁.merge := by
    simpa [applyNewEvent, hb] using hBA
  have hzAid : zA.id ≠ b.id := by show a.id ≠ b.id; exact hab
  obtain ⟨mB, hmB⟩ := (applyNewInsertion_invisible (stepState G ctx b) posA zA rfl
    (by rw [hlenS]; exact hposA) b.id ib vb hzAid).mpr ⟨_, hBA'⟩
  -- order b, a
  have hB : applyNewEvent (stepState G ctx b) b = some mB := by
    simp only [applyNewEvent, hb]; exact hmB
  let cB : ReplayContext := { merge := mB, applied := ctx.applied ++ [b], prepareVersion := b.id :: parentVersionIds G b }
  have hcB : replayOneEvent G ctx b = some cB :=
    walk_step_backward G _ pre (a :: post) b ctx mB hvalid h₂ rfl hr hB
  have hrB := fold_append_one G pre b ctx cB hr hcB
  obtain ⟨gB, hgB, hposB, hdB, hSB⟩ := stepState_after_ins G ctx b a ib vb mB hWab hmB
  let nB := newRecord (stepState G ctx b).items b.id vb gB
  let posB := scanInsertionGap (stepState G ctx b).items nB gB
  let zB : MergeItem := invisibleRecord nB
  have hzBid : zB.id ≠ a.id := by show b.id ≠ a.id; exact Ne.symm hab
  obtain ⟨mA2, hmA2⟩ := (applyNewInsertion_invisible (stepState G ctx a) posB zB rfl
    (by rw [hlenS]; exact hposB) a.id ia va hzBid).mp ⟨_, hA'⟩
  have hAB : applyNewEvent (stepState G cB a) a = some mA2 := by
    simp only [applyNewEvent, ha]; rw [hSB cB rfl]; exact hmA2
  have hcBA := walk_step_backward G _ (pre ++ [b]) post a cB mA2 hvalid (by simpa using h₂) rfl hrB hAB
  refine ⟨_, fold_two G ctx b a cB _ hcB hcBA, ?_⟩
  -- the second insertion of each order creates the same record as the first of the other
  obtain ⟨gB', hgB', hiB', hdelB'⟩ := applyNewInsertion_record _ _ b.id ib vb hBA'
  obtain ⟨gA', hgA', hiA', hdelA'⟩ := applyNewInsertion_record _ _ a.id ia va hmA2
  have hrecB : newRecord ((stepState G ctx b).items.insertIdx posA zA) b.id vb gB' = nB := by
    show newRecord _ b.id vb gB' = newRecord _ b.id vb gB
    unfold newRecord
    rw [insertOrigins_invisible _ posA zA rfl (by rw [hlenS]; exact hposA) ib gB gB' hgB hgB']
  have hrecA : newRecord ((stepState G ctx a).items.insertIdx posB zB) a.id va gA' = nA := by
    show newRecord _ a.id va gA' = newRecord _ a.id va gA
    unfold newRecord
    rw [insertOrigins_invisible _ posB zB rfl (by rw [hlenS]; exact hposB) ia gA gA' hgA hgA']
  have hc₁ : (c₁.merge.items.map itemCore).Perm (itemCore nB :: itemCore nA :: ctx.merge.items.map itemCore) := by
    rw [hiB', hrecB]
    refine (core_list_perm _ _ _ ?_).trans ?_
    · have := scanInsertionGap_le ((stepState G ctx b).items.insertIdx posA zA)
        (newRecord ((stepState G ctx b).items.insertIdx posA zA) b.id vb gB') gB'
        (prepareGapIndex_spec _ _ _ hgB').1
      rw [hrecB] at this; exact this
    · refine List.Perm.cons _ ?_
      refine (core_list_perm _ _ _ (by rw [hlenS]; exact hposA)).trans ?_
      rw [hcoreL]; exact List.Perm.refl _
  have hc₂ : (mA2.items.map itemCore).Perm (itemCore nA :: itemCore nB :: ctx.merge.items.map itemCore) := by
    rw [hiA', hrecA]
    refine (core_list_perm _ _ _ ?_).trans ?_
    · have := scanInsertionGap_le ((stepState G ctx a).items.insertIdx posB zB)
        (newRecord ((stepState G ctx a).items.insertIdx posB zB) a.id va gA') gA'
        (prepareGapIndex_spec _ _ _ hgA').1
      rw [hrecA] at this; exact this
    · refine List.Perm.cons _ ?_
      refine (core_list_perm _ _ _ (by rw [hlenS]; exact hposB)).trans ?_
      rw [hcoreL]; exact List.Perm.refl _
  -- apply the canonical-order law to the two prefixes
  have hfold₁ : (pre ++ [a, b]).foldlM (replayOneEvent G) emptyReplayContext = some c₁ := by
    rw [List.foldlM_append, hr]; simpa using h
  have hfold₂ : (pre ++ [b, a]).foldlM (replayOneEvent G) emptyReplayContext =
      some { merge := mA2, applied := cB.applied ++ [a], prepareVersion := a.id :: parentVersionIds G a } := by
    rw [List.foldlM_append, hr]
    simpa using fold_two G ctx b a cB _ hcB hcBA
  have ht₁ : TopoOrder G (pre ++ [a, b]) := topo_prefix G _ post (by simpa using h₁)
  have ht₂ : TopoOrder G (pre ++ [b, a]) := topo_prefix G _ post (by simpa using h₂)
  have hmem : ∀ e, e ∈ pre ++ [a, b] ↔ e ∈ pre ++ [b, a] := by
    intro e; simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · cases h
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · cases h
  have hitems := hC G _ _ c₁ _ hvalid ht₁ ht₂ hmem hfold₁ hfold₂
    (hc₁.trans ((List.Perm.swap _ _ _).trans hc₂.symm))
  refine ⟨hitems, ?_, ?_⟩
  · intro r
    show r ∈ c₁.merge.deletions ↔ r ∈ mA2.deletions
    rw [hdelB', hdelA']
    exact Iff.rfl
  · intro x
    have happ₁ : c₁.applied = ctx.applied ++ [a] ++ [b] := by
      rw [replayOneEvent_applied_exact G cA c₁ b hcAB, replayOneEvent_applied_exact G ctx cA a hcA]
    show x ∈ c₁.applied ↔ x ∈ (ctx.applied ++ [b]) ++ [a]
    rw [happ₁]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- **The strong list specification from the canonical-order law.** -/
theorem egWalker_strong_list_spec_of_canonical (hC : CanonicalOrderLaw) :
    StrongListSpec egWalkerReplayTotal :=
  egWalker_strong_list_spec_of_insertion_swap (insertionSwapLaw_of_canonical hC)

end EgWalker
