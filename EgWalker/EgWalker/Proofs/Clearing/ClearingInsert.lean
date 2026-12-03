import EgWalker.Proofs.Clearing.ClearingShift

/-!
# Full clearing: one insertion on related prepared lists

`Pb` is a prepared record list of the basic replay after a critical version,
`Pc` the corresponding list of the cleared replay. They agree up to
`rightParent` once the old tombstones `T` are removed from `Pb`:
`eraseRPs Pc = eraseRPs (dropIds T Pb)`. `O` is the set of old IDs (the
critical prefix), `T ⊆ O`.

Facts about `Pb` (`CPrep`):
* old records are present, old tombstones are prepare-invisible;
* the first kept record after an old tombstone is old (from `TombSucc`);
* origins of old records are old; origins of new records are not old tombstones;
* origins are records, and a new record lies after its origin;
* **(J)** no old record lies strictly between a new record's origin and the record;
* the prepare version is closed under origins.

`PairCls` says every new record's right parents (basic, cleared) are in the same
class (`Cls`): both far, or equal and near.

Main results: the new record's right parents are in the same class
(`newRecord_cls`), and the scans agree (`scan_rel`).

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- Facts about a record list that depend only on IDs, origins and order. -/
structure ShapeFacts (O T : List EventId) (L : MergeItems) : Prop where
  nd : (L.map MergeItem.id).Nodup
  oldOl : ∀ x ∈ L, x.id ∈ O → ∀ w, x.originLeft = some w → w ∈ O
  newOl : ∀ x ∈ L, x.id ∉ O → OkOrigin T x.originLeft
  keys : ∀ x ∈ L, ∀ w, x.originLeft = some w → w ∈ L.map MergeItem.id
  olBefore : ∀ j x, L[j]? = some x → x.id ∉ O → leftAnchorPosition L x.originLeft ≤ j
  J : ∀ j x k o, L[j]? = some x → x.id ∉ O → L[k]? = some o → o.id ∈ O →
    leftAnchorPosition L x.originLeft ≤ k → j < k

/-- Facts about a prepared basic list after the critical version. -/
structure CPrep (O T : List EventId) (P : MergeItems) : Prop where
  shape : ShapeFacts O T P
  TO : ∀ x ∈ T, x ∈ O
  pres : ∀ x ∈ P, x.id ∈ O → x.prepareCount ≠ 0
  tomb : ∀ x ∈ P, x.id ∈ T → x.prepareCount ≥ 2
  succ : ∀ j y, P[j]? = some y → y.id ∈ T → ∀ z, (dropIds T P)[sig T P j]? = some z → z.id ∈ O
  clos : ∀ x ∈ P, x.prepareCount > 0 → ∀ w, x.originLeft = some w →
    ∀ y ∈ P, y.id = w → y.prepareCount > 0

/-- Right parents of corresponding new records are in the same class. -/
def PairCls (O : List EventId) (Lb Lc : MergeItems) : Prop :=
  ∀ x ∈ Lb, x.id ∉ O → ∀ x' ∈ Lc, x'.id = x.id →
    Cls O Lb Lc x.originLeft x.rightParent x'.rightParent

/-! ## Generic facts about first present / first old records -/

theorem firstPresent_eq (M : MergeItems) (a j : Nat) (haj : a ≤ j) (hreg : Region M a j)
    (hj : ∀ z, M[j]? = some z → z.prepareCount ≠ 0) : firstPresentAfter M a = M[j]? := by
  unfold firstPresentAfter
  apply find_drop_eq' _ M a j haj
  · intro i h1 h2 z hz; simp [hreg i z h1 h2 hz]
  · intro z hz; have := hj z hz; simp; omega

theorem nextOld_eq (O : List EventId) (M : MergeItems) (l : Option EventId) (a j : Nat)
    (ha : leftAnchorPosition M l = a) (haj : a ≤ j) (hreg : Region M a j)
    (hpres : ∀ z ∈ M, z.id ∈ O → z.prepareCount ≠ 0)
    (hj : ∀ z, M[j]? = some z → z.id ∈ O) : nextOld O M l = M[j]? := by
  unfold nextOld
  rw [ha]
  apply find_drop_eq' _ M a j haj
  · intro i h1 h2 z hz
    cases hc : O.contains z.id
    · rfl
    · exact absurd (hreg i z h1 h2 hz) (hpres z (List.mem_of_getElem? hz) (mem_of_contains hc))
  · intro z hz; exact contains_of_mem (hj z hz)

theorem rp_eq_far (O : List EventId) (M : MergeItems) (a : Nat) (l : Option EventId)
    (h : firstPresentAfter M a = nextOld O M l) : insertionRightParent M a l = farRP O M l := by
  unfold insertionRightParent farRP; rw [h]; rfl

/-- A new first present record lies before the next old record. -/
theorem beforeNext_first (O : List EventId) (M : MergeItems) (hnd : (M.map MergeItem.id).Nodup)
    (l : Option EventId) (a j : Nat) (ha : leftAnchorPosition M l = a) (haj : a ≤ j)
    (hreg : Region M a j) (hpres : ∀ z ∈ M, z.id ∈ O → z.prepareCount ≠ 0)
    (p : MergeItem) (hp : M[j]? = some p) (hpO : p.id ∉ O) : BeforeNext O M l p.id := by
  intro z hz
  obtain ⟨jz, h1, _, _, h4, h5⟩ := find_drop_index (fun x : MergeItem => O.contains x.id) M a
  have hzj : M[jz]? = some z := by
    unfold nextOld at hz; rw [ha, h5] at hz; exact hz
  have hzO : z.id ∈ O := mem_of_contains (h4 z hzj)
  rw [rightAnchor_getElem M hnd j p hp, rightAnchor_getElem M hnd jz z hzj]
  rcases Nat.lt_trichotomy jz j with hlt | heq | hgt
  · exact absurd (hreg jz z h1 hlt hzj) (hpres z (List.mem_of_getElem? hzj) hzO)
  · subst heq; rw [hp] at hzj; cases hzj; exact absurd hzO hpO
  · exact hgt

/-! ## The gap and the new record's origin -/

section
variable {O T : List EventId} {Pb Pc : MergeItems}

theorem CPrep.invis (H : CPrep O T Pb) : ∀ x ∈ Pb, x.id ∈ T → visibleInPrepare x = false := by
  intro x hx hT
  have := H.tomb x hx hT
  unfold visibleInPrepare
  cases hb : (x.prepareCount == 1)
  · rfl
  · rw [beq_iff_eq] at hb; omega

theorem CPrep.keptOfCount0 (H : CPrep O T Pb) (x : MergeItem) (hx : x ∈ Pb)
    (hc : x.prepareCount = 0) : x.id ∉ O := fun h => H.pres x hx h hc

theorem presC (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb)) :
    ∀ z ∈ Pc, z.id ∈ O → z.prepareCount ≠ 0 := by
  intro z hz hO
  obtain ⟨z0, hz0, _, he⟩ := rel_mem T Pb Pc hE z hz
  rw [eraseRP_count he]; exact H.pres z0 hz0 (eraseRP_id he ▸ hO)

theorem oldOlC (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb)) :
    ∀ z ∈ Pc, z.id ∈ O → ∀ w, z.originLeft = some w → w ∈ O := by
  intro z hz hO w hw
  obtain ⟨z0, hz0, _, he⟩ := rel_mem T Pb Pc hE z hz
  exact H.shape.oldOl z0 hz0 (eraseRP_id he ▸ hO) w (eraseRP_ol he ▸ hw)

/-- Facts about the gap of a new insertion and its origin. -/
theorem gap_facts (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb))
    (idx g : Nat) (hgap : prepareGapIndex Pb idx = some g) :
    g ≤ Pb.length ∧
    leftAnchorPosition Pb (insertOrigins Pb g).1 = g ∧
    OkOrigin T (insertOrigins Pb g).1 ∧
    (∀ u, (insertOrigins Pb g).1 = some u → u ∈ Pb.map MergeItem.id) ∧
    ((insertOrigins Pb g).1 = none ∨
      (g ≥ 1 ∧ ∃ y, Pb[g - 1]? = some y ∧ (insertOrigins Pb g).1 = some y.id ∧ y.prepareCount = 1)) ∧
    prepareGapIndex Pc idx = some (sig T Pb g) ∧
    (insertOrigins Pc (sig T Pb g)).1 = (insertOrigins Pb g).1 ∧
    leftAnchorPosition Pc (insertOrigins Pb g).1 = sig T Pb g := by
  have hnd := H.shape.nd
  have hndC := rel_nodup T Pb Pc hE hnd
  have hgl := (prepareGapIndex_spec _ _ _ hgap).1
  have hgapC : prepareGapIndex Pc idx = some (sig T Pb g) := by
    rw [← prepareGapIndex_erase, hE, prepareGapIndex_erase,
      prepareGapIndex_dropIds T Pb H.invis idx, hgap]; rfl
  by_cases hg0 : g = 0
  · subst hg0
    have hs0 : sig T Pb 0 = 0 := sig_zero T Pb
    have hol : (insertOrigins Pb 0).1 = none := by simp [insertOrigins]
    have holC : (insertOrigins Pc 0).1 = none := by simp [insertOrigins]
    rw [hs0, hol, holC]
    refine ⟨hgl, rfl, ?_, ?_, Or.inl rfl, ?_, rfl, rfl⟩
    · intro v hv; cases hv
    · intro u hu; cases hu
    · rw [hgapC, hs0]
  · obtain ⟨y, hy, hvis⟩ := gap_left_visible Pb idx g hgap hg0
    have hyc : y.prepareCount = 1 := by unfold visibleInPrepare at hvis; exact beq_iff_eq.mp hvis
    have hyT : y.id ∉ T := fun hT => by have := H.tomb y (List.mem_of_getElem? hy) hT; omega
    have hs := sig_succ_keep T Pb (g - 1) y hy hyT
    rw [show g - 1 + 1 = g by omega] at hs
    obtain ⟨y', hy', hyy⟩ := erase_getElem_rel T Pb Pc hE (g - 1) y hy hyT
    have hol : (insertOrigins Pb g).1 = some y.id := by
      simp [insertOrigins, hg0, hy]
    have holC : (insertOrigins Pc (sig T Pb g)).1 = some y.id := by
      have hne : sig T Pb g ≠ 0 := by omega
      simp only [insertOrigins, beq_iff_eq, hne, ite_false]
      rw [hs, Nat.add_sub_cancel, hy']; simp [eraseRP_id hyy]
    refine ⟨hgl, ?_, ?_, ?_, Or.inr ⟨by omega, y, hy, hol, hyc⟩, hgapC, by rw [holC, hol], ?_⟩
    · rw [hol]; simp only [leftAnchorPosition, recordIndexOfId_getElem Pb hnd (g - 1) y hy]
      simp; omega
    · rw [hol]; intro v hv; cases hv; exact hyT
    · rw [hol]; intro u hu; cases hu; exact List.mem_map_of_mem (List.mem_of_getElem? hy)
    · rw [hol]
      have := recordIndexOfId_getElem Pc hndC _ y' hy'
      rw [eraseRP_id hyy] at this
      simp only [leftAnchorPosition, this, Option.getD_some]; omega

/-- The scanned region after a gap, in both lists. `jp` is the index of the
    first present basic record after the gap (or the end). -/
theorem region_facts (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb))
    (g : Nat) (hgl : g ≤ Pb.length) :
    ∃ jp, g ≤ jp ∧ jp ≤ Pb.length ∧ Region Pb g jp ∧
      (∀ z, Pb[jp]? = some z → z.prepareCount ≠ 0) ∧
      firstPresentAfter Pb g = Pb[jp]? ∧
      Region Pc (sig T Pb g) (sig T Pb jp) ∧
      sig T Pb g ≤ sig T Pb jp ∧
      (∀ z, Pc[sig T Pb jp]? = some z → z.prepareCount ≠ 0) ∧
      firstPresentAfter Pc (sig T Pb g) = Pc[sig T Pb jp]? ∧
      (Pb[jp]? = none → Pc[sig T Pb jp]? = none) ∧
      (∀ p, Pb[jp]? = some p → p.id ∉ T → ∃ p', Pc[sig T Pb jp]? = some p' ∧ eraseRP p' = eraseRP p) ∧
      (∀ p, Pb[jp]? = some p → p.id ∈ T → ∀ z, Pc[sig T Pb jp]? = some z → z.id ∈ O) := by
  have hlenC := eraseRPs_length_rel T Pb Pc hE
  obtain ⟨jp, h1, h2, h3, h4, h5⟩ := find_drop_index (fun item : MergeItem => decide (item.prepareCount > 0)) Pb g
  have hjl : jp ≤ Pb.length := by simp at h2; omega
  have hreg : Region Pb g jp := by
    intro i z hi1 hi2 hz; have := h3 i hi1 hi2 z hz; simpa using this
  have hpres : ∀ z, Pb[jp]? = some z → z.prepareCount ≠ 0 := by
    intro z hz; have := h4 z hz; simp at this; omega
  have hkept : ∀ i, i < jp - g → ∀ z, Pb[g + i]? = some z → z.id ∉ T := by
    intro i hi z hz hT
    have := H.tomb z (List.mem_of_getElem? hz) hT
    have := hreg (g + i) z (by omega) (by omega) hz
    omega
  have hsigk : ∀ i, i ≤ jp - g → sig T Pb (g + i) = sig T Pb g + i := fun i hi =>
    sig_add_kept T Pb g i (fun i' hi' z hz => hkept i' (by omega) z hz) (by omega)
  have hsjp : sig T Pb jp = sig T Pb g + (jp - g) := by
    have := hsigk (jp - g) (Nat.le_refl _); rwa [show g + (jp - g) = jp by omega] at this
  have hregC : Region Pc (sig T Pb g) (sig T Pb jp) := by
    intro k z hk1 hk2 hz
    have hi : k - sig T Pb g < jp - g := by omega
    have hlt : g + (k - sig T Pb g) < Pb.length := by omega
    have hy : Pb[g + (k - sig T Pb g)]? = some Pb[g + (k - sig T Pb g)] := List.getElem?_eq_getElem hlt
    obtain ⟨y', hy', hyy⟩ := erase_getElem_rel T Pb Pc hE _ _ hy (hkept _ hi _ hy)
    rw [hsigk _ (by omega), show sig T Pb g + (k - sig T Pb g) = k by omega, hz] at hy'
    cases hy'
    rw [eraseRP_count hyy]
    exact hreg _ _ (by omega) (by omega) hy
  have hnone : Pb[jp]? = none → Pc[sig T Pb jp]? = none := by
    intro hn
    have hj : jp = Pb.length := by
      rcases Nat.lt_or_ge jp Pb.length with h | h
      · rw [List.getElem?_eq_getElem h] at hn; cases hn
      · omega
    rw [hj, sig_length, ← hlenC]; exact List.getElem?_eq_none (Nat.le_refl _)
  have hkeep : ∀ p, Pb[jp]? = some p → p.id ∉ T →
      ∃ p', Pc[sig T Pb jp]? = some p' ∧ eraseRP p' = eraseRP p :=
    fun p hp hpT => erase_getElem_rel T Pb Pc hE jp p hp hpT
  have hdropT : ∀ p, Pb[jp]? = some p → p.id ∈ T → ∀ z, Pc[sig T Pb jp]? = some z → z.id ∈ O := by
    intro p hp hpT z hz
    obtain ⟨z0, hz0, he⟩ := rel_getElem T Pb Pc hE _ z hz
    rw [eraseRP_id he]; exact H.succ jp p hp hpT z0 hz0
  have hpresC : ∀ z, Pc[sig T Pb jp]? = some z → z.prepareCount ≠ 0 := by
    intro z hz
    cases hb : Pb[jp]? with
    | none => rw [hnone hb] at hz; cases hz
    | some p =>
        by_cases hpT : p.id ∈ T
        · exact presC H hE z (List.mem_of_getElem? hz) (hdropT p hb hpT z hz)
        · obtain ⟨p', hp', hpp⟩ := hkeep p hb hpT
          rw [hp'] at hz; cases hz
          rw [eraseRP_count hpp]; exact hpres p hb
  refine ⟨jp, h1, hjl, hreg, hpres, h5, hregC, by omega, hpresC,
    firstPresent_eq Pc _ _ (by omega) hregC hpresC, hnone, hkeep, hdropT⟩

/-- **A new first present record has the gap's origin**, when that origin is
    old or the list start. This uses (J), origin closure, and that a record
    comes after its origin. -/
theorem first_new_ol (H : CPrep O T Pb) (g jp : Nat) (hjp : g ≤ jp) (hreg : Region Pb g jp)
    (p : MergeItem) (hp : Pb[jp]? = some p) (hpc : p.prepareCount ≠ 0) (hpO : p.id ∉ O)
    (l : Option EventId) (hla : leftAnchorPosition Pb l = g)
    (hl : l = none ∨ (g ≥ 1 ∧ ∃ y, Pb[g - 1]? = some y ∧ l = some y.id ∧ y.id ∈ O)) :
    p.originLeft = l := by
  have hpm : p ∈ Pb := List.mem_of_getElem? hp
  cases hpol : p.originLeft with
  | none =>
      rcases hl with hl0 | ⟨hg1, y, hy, _, hyO⟩
      · rw [hl0]
      · exfalso
        have := H.shape.J jp p (g - 1) y hp hpO hy hyO (by rw [hpol]; simp [leftAnchorPosition])
        omega
  | some u =>
      have hu := H.shape.keys p hpm u hpol
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ku, hku, e⟩ := List.getElem_of_mem hy0
      have hgu : Pb[ku]? = some y0 := by rw [List.getElem?_eq_getElem hku, e]
      have hla_u : leftAnchorPosition Pb (some y0.id) = ku + 1 := by
        simp [leftAnchorPosition, recordIndexOfId_getElem Pb H.shape.nd ku y0 hgu]
      have hob := H.shape.olBefore jp p hp hpO
      rw [hpol, hla_u] at hob
      have hcl := H.clos p hpm (by omega) y0.id hpol y0 hy0 rfl
      have hkg : ku < g := by
        rcases Nat.lt_or_ge ku g with h | h
        · exact h
        · exact absurd (hreg ku y0 h (by omega) hgu) (by omega)
      rcases hl with hl0 | ⟨hg1, y, hy, hly, hyO⟩
      · rw [hl0] at hla; simp [leftAnchorPosition] at hla; omega
      · rcases Nat.lt_or_ge ku (g - 1) with h | h
        · exfalso
          have := H.shape.J jp p (g - 1) y hp hpO hy hyO (by rw [hpol, hla_u]; omega)
          omega
        · have hk : ku = g - 1 := by omega
          rw [hk, hy] at hgu; cases hgu; rw [hly]

/-- **The new record's right parents (basic, cleared) are in the same class.** -/
theorem newRecord_cls (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb))
    (idx g : Nat) (hgap : prepareGapIndex Pb idx = some g) :
    Cls O Pb Pc (insertOrigins Pb g).1 (insertOrigins Pb g).2 (insertOrigins Pc (sig T Pb g)).2 := by
  obtain ⟨hgl, hla, _, _, hlcase, _, holC, hlaC⟩ := gap_facts H hE idx g hgap
  obtain ⟨jp, h1, _, hreg, hpres, hfp, hregC, hsle, _, hfpC, hnone, hkeep, hdropT⟩ :=
    region_facts H hE g hgl
  generalize hl : (insertOrigins Pb g).1 = l at hla hlcase holC hlaC
  have hrB : (insertOrigins Pb g).2 = insertionRightParent Pb g l := by
    rw [← hl]; rfl
  have hrC : (insertOrigins Pc (sig T Pb g)).2 = insertionRightParent Pc (sig T Pb g) l := by
    rw [← holC]; rfl
  rw [hrB, hrC]
  have hpC := presC H hE
  -- far case: the first present basic record is old, or there is none
  have far : (∀ z, Pb[jp]? = some z → z.id ∈ O) → (∀ z, Pc[sig T Pb jp]? = some z → z.id ∈ O) →
      Cls O Pb Pc l (insertionRightParent Pb g l) (insertionRightParent Pc (sig T Pb g) l) := by
    intro hb hc
    left
    constructor
    · apply rp_eq_far
      rw [hfp, nextOld_eq O Pb l g jp hla h1 hreg H.pres hb]
    · apply rp_eq_far
      rw [hfpC, nextOld_eq O Pc l _ _ hlaC hsle hregC hpC hc]
  cases hb : Pb[jp]? with
  | none =>
      apply far
      · intro z hz; rw [hb] at hz; cases hz
      · intro z hz; rw [hnone hb] at hz; cases hz
  | some p =>
      by_cases hpO : p.id ∈ O
      · apply far
        · intro z hz; rw [hb] at hz; cases hz; exact hpO
        · intro z hz
          by_cases hpT : p.id ∈ T
          · exact hdropT p hb hpT z hz
          · obtain ⟨p', hp', hpp⟩ := hkeep p hb hpT
            rw [hp'] at hz; cases hz; rw [eraseRP_id hpp]; exact hpO
      · have hpT : p.id ∉ T := fun h => hpO (H.TO _ h)
        obtain ⟨p', hp', hpp⟩ := hkeep p hb hpT
        have hpc := hpres p hb
        have eB : insertionRightParent Pb g l = if p.originLeft == l then some p.id else none := by
          unfold insertionRightParent; rw [hfp, hb]
        have eC : insertionRightParent Pc (sig T Pb g) l = if p.originLeft == l then some p.id else none := by
          unfold insertionRightParent; rw [hfpC, hp']; simp only [eraseRP_ol hpp, eraseRP_id hpp]
        rw [eB, eC]
        right
        refine ⟨rfl, ?_⟩
        by_cases hpl : p.originLeft = l
        · right
          refine ⟨p.id, by rw [hpl, (opt_eid_beq_iff l l).mpr rfl]; rfl, hpO, List.mem_map_of_mem (List.mem_of_getElem? hb), ?_, ?_⟩
          · exact beforeNext_first O Pb H.shape.nd l g jp hla h1 hreg H.pres p hb hpO
          · have := beforeNext_first O Pc (rel_nodup T Pb Pc hE H.shape.nd) l _ _ hlaC hsle hregC hpC
              p' hp' (by rw [eraseRP_id hpp]; exact hpO)
            rwa [eraseRP_id hpp] at this
        · left
          have hne : (p.originLeft == l) = false := by
            cases h : (p.originLeft == l)
            · rfl
            · exact absurd ((opt_eid_beq_iff _ _).mp h) hpl
          refine ⟨by rw [hne]; rfl, ?_⟩
          rcases hlcase with hl0 | ⟨hg1, y, hy, hly, _⟩
          · exact absurd (first_new_ol H g jp h1 hreg p hb hpc hpO l hla (Or.inl hl0)) hpl
          · refine ⟨y.id, hly, fun hyO => hpl ?_⟩
            exact first_new_ol H g jp h1 hreg p hb hpc hpO l hla (Or.inr ⟨hg1, y, hy, hly, hyO⟩)

/-- For a new origin, the far right parent is `none` (old records have old origins). -/
theorem farRP_newOrigin (O : List EventId) (M : MergeItems)
    (hold : ∀ z ∈ M, z.id ∈ O → ∀ w, z.originLeft = some w → w ∈ O)
    (w : EventId) (hw : w ∉ O) : farRP O M (some w) = none := by
  unfold farRP
  cases hn : nextOld O M (some w) with
  | none => rfl
  | some d =>
      obtain ⟨hd, hdO⟩ := nextOld_mem O M _ d hn
      simp only
      have : (d.originLeft == some w) = false := by
        cases h : (d.originLeft == some w)
        · rfl
        · exact absurd (hold d hd hdO w ((opt_eid_beq_iff _ _).mp h)) hw
      rw [this]; rfl

/-- **The insertion scans agree** (up to the reindexing `sig`). -/
theorem scan_rel (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb))
    (hC : PairCls O Pb Pc) (idx g : Nat) (hgap : prepareGapIndex Pb idx = some g)
    (id : EventId) (v : Char) :
    scanInsertionGap Pc (newRecord Pc id v (sig T Pb g)) (sig T Pb g) =
      sig T Pb (scanInsertionGap Pb (newRecord Pb id v g) g) := by
  obtain ⟨_, _, hokl, hlmem, _, _, holC, _⟩ := gap_facts H hE idx g hgap
  have hcls := newRecord_cls H hE idx g hgap
  have hnd := H.shape.nd
  unfold scanInsertionGap
  dsimp only
  refine loop_rel T Pb Pc hE (newRecord Pb id v g) (newRecord Pc id v (sig T Pb g)) rfl _ _ _ _
    (Pb.length - g) g g false rfl ?_ ?_
  · intro j y _ _ hy hyT
    refine ⟨by have := H.tomb y (List.mem_of_getElem? hy) hyT; omega, ?_⟩
    intro z hz
    obtain ⟨z0, hz0, he⟩ := rel_getElem T Pb Pc hE _ z hz
    exact presC H hE z (List.mem_of_getElem? hz) (by rw [eraseRP_id he]; exact H.succ j y hy hyT z0 hz0)
  · intro j y y' _ _ hy hc hyT hy'
    obtain ⟨y'', hy'', hyy⟩ := erase_getElem_rel T Pb Pc hE j y hy hyT
    rw [hy'] at hy''; cases hy''
    have hym := List.mem_of_getElem? hy
    have hyO := H.keptOfCount0 y hym hc
    have hnol : (newRecord Pc id v (sig T Pb g)).originLeft = (newRecord Pb id v g).originLeft := holC
    rw [eraseRP_ol hyy, hnol, leftAnchor_rel T Pb Pc hE, leftAnchor_rel T Pb Pc hE]
    obtain ⟨a1, a2⟩ := leftAnchor_cmp T Pb hnd y.originLeft (newRecord Pb id v g).originLeft
      (H.shape.newOl y hym hyO) hokl
    refine ⟨a1, a2, ?_⟩
    intro heq
    have hol : y.originLeft = (insertOrigins Pb g).1 :=
      leftAnchor_inj Pb hnd _ _ (H.shape.keys y hym) hlmem heq
    have hfar : ∀ w, (insertOrigins Pb g).1 = some w → w ∉ O →
        farRP O Pb (insertOrigins Pb g).1 = none ∧ farRP O Pc (insertOrigins Pb g).1 = none := by
      intro w hw hwO
      rw [hw]
      exact ⟨farRP_newOrigin O Pb H.shape.oldOl w hwO, farRP_newOrigin O Pc (oldOlC H hE) w hwO⟩
    have hy'id : y'.id = y.id := eraseRP_id hyy
    have hcy := hC y hym hyO y' (List.mem_of_getElem? hy') hy'id
    rw [hol] at hcy
    exact cls_cmp O T Pb Pc hE hnd H.TO _ hfar _ _ _ _ hcy hcls

end

/-! ## After the insertion -/

theorem leftAnchor_insertIdx_le (L : MergeItems) (d : Nat) (m : MergeItem) (hd : d ≤ L.length)
    (hnd : (L.map MergeItem.id).Nodup) (hm : m.id ∉ L.map MergeItem.id) (w : Option EventId)
    (hw : ∀ u, w = some u → u ∈ L.map MergeItem.id) (k : Nat) :
    leftAnchorPosition (L.insertIdx d m) w ≤ sh d k ↔ leftAnchorPosition L w ≤ k := by
  cases w with
  | none => simp [leftAnchorPosition]
  | some u =>
      have e1 : leftAnchorPosition (L.insertIdx d m) (some u) =
          rightAnchorPosition (L.insertIdx d m) (some u) + 1 := rfl
      have e2 : leftAnchorPosition L (some u) = rightAnchorPosition L (some u) + 1 := rfl
      rw [e1, e2, rightAnchor_insertIdx L d m hd hnd hm u (hw u rfl)]
      have := sh_lt_iff d (rightAnchorPosition L (some u)) k
      omega

section
variable {O T : List EventId} {Pb Pc : MergeItems}

/-- The basic list after the insertion still has the shape facts. -/
theorem shape_insert (H : CPrep O T Pb) (hE : eraseRPs Pc = eraseRPs (dropIds T Pb))
    (idx g : Nat) (hgap : prepareGapIndex Pb idx = some g) (id : EventId) (v : Char)
    (hid : id ∉ O) (hfresh : id ∉ Pb.map MergeItem.id) (d : Nat) (hgd : g ≤ d) (hdl : d ≤ Pb.length)
    (hdp : ∀ k o, Pb[k]? = some o → g ≤ k → o.prepareCount ≠ 0 → d ≤ k) :
    ShapeFacts O T (Pb.insertIdx d (newRecord Pb id v g)) := by
  obtain ⟨_, hla, hokl, hlmem, hlcase, _, _, _⟩ := gap_facts H hE idx g hgap
  have hnd := H.shape.nd
  generalize hn : newRecord Pb id v g = n
  have hnid : n.id = id := by rw [← hn]; rfl
  have hnol : n.originLeft = (insertOrigins Pb g).1 := by rw [← hn]; rfl
  have hm : n.id ∉ Pb.map MergeItem.id := hnid ▸ hfresh
  have hmem : ∀ x, x ∈ Pb.insertIdx d n → x = n ∨ x ∈ Pb := fun x hx =>
    (List.mem_insertIdx hdl).mp hx
  have hsub : ∀ u, u ∈ Pb.map MergeItem.id → u ∈ (Pb.insertIdx d n).map MergeItem.id :=
    fun u hu => (mem_ids_insertIdx Pb d n hdl u).mpr (Or.inr hu)
  -- the new record's left anchor in the new list is the gap
  have hlaEq : leftAnchorPosition (Pb.insertIdx d n) n.originLeft = g := by
    rw [hnol]
    rcases hlcase with hl0 | ⟨hg1, y, hy, hly, _⟩
    · rw [hl0]; rw [hl0] at hla; exact hla
    · rw [hly]
      have e1 : leftAnchorPosition (Pb.insertIdx d n) (some y.id) =
          rightAnchorPosition (Pb.insertIdx d n) (some y.id) + 1 := rfl
      rw [e1, rightAnchor_insertIdx Pb d n hdl hnd hm y.id (List.mem_map_of_mem (List.mem_of_getElem? hy)),
        rightAnchor_getElem Pb hnd (g - 1) y hy]
      simp only [sh]; rw [ite_eq_left (by omega)]; omega
  have hlaN : leftAnchorPosition (Pb.insertIdx d n) n.originLeft ≤ d ∧
      ∀ k, leftAnchorPosition (Pb.insertIdx d n) n.originLeft ≤ sh d k → g ≤ k := by
    rw [hlaEq]
    refine ⟨hgd, fun k hk => ?_⟩
    simp only [sh] at hk; split at hk <;> omega
  refine ⟨nodup_insertIdx Pb d n hdl hnd hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxO w hw
    rcases hmem x hx with rfl | hx
    · exact absurd (hnid ▸ hxO) hid
    · exact H.shape.oldOl x hx hxO w hw
  · intro x hx hxO
    rcases hmem x hx with rfl | hx
    · rw [hnol]; exact hokl
    · exact H.shape.newOl x hx hxO
  · intro x hx w hw
    rcases hmem x hx with rfl | hx
    · rw [hnol] at hw; exact hsub w (hlmem w hw)
    · exact hsub w (H.shape.keys x hx w hw)
  · intro j x hj hxO
    rcases getElem?_insertIdx_cases Pb d j n x hj with ⟨rfl, rfl⟩ | ⟨k, rfl, hk⟩
    · exact hlaN.1
    · have hxm := List.mem_of_getElem? hk
      rw [leftAnchor_insertIdx_le Pb d n hdl hnd hm _ (H.shape.keys x hxm)]
      exact H.shape.olBefore k x hk hxO
  · intro j x k' o hj hxO hk' hoO hle
    rcases getElem?_insertIdx_cases Pb d k' n o hk' with ⟨_, rfl⟩ | ⟨k, rfl, hk⟩
    · exact absurd (hnid ▸ hoO) hid
    · rcases getElem?_insertIdx_cases Pb d j n x hj with ⟨rfl, rfl⟩ | ⟨kx, rfl, hkx⟩
      · have hgk := hlaN.2 k hle
        have hdk := hdp k o hk hgk (H.pres o (List.mem_of_getElem? hk) hoO)
        simp only [sh]; split <;> omega
      · have hxm := List.mem_of_getElem? hkx
        rw [leftAnchor_insertIdx_le Pb d n hdl hnd hm _ (H.shape.keys x hxm)] at hle
        have := H.shape.J kx x k o hkx hxO hk hoO hle
        exact (sh_lt_iff d kx k).mpr this

/-- A class is preserved by inserting the new record into both lists. -/
theorem cls_insertIdx (hE : eraseRPs Pc = eraseRPs (dropIds T Pb)) (hnd : (Pb.map MergeItem.id).Nodup)
    (hTO : ∀ x ∈ T, x ∈ O) (n nc : MergeItem) (hnc : nc.id = n.id) (hnO : n.id ∉ O)
    (hm : n.id ∉ Pb.map MergeItem.id) (d d' : Nat) (hd : d ≤ Pb.length) (hd' : d' ≤ Pc.length)
    (l : Option EventId) (hl : ∀ w, l = some w → w ≠ n.id) (r r' : Option EventId)
    (h : Cls O Pb Pc l r r') : Cls O (Pb.insertIdx d n) (Pc.insertIdx d' nc) l r r' := by
  have hndC := rel_nodup T Pb Pc hE hnd
  have hmC : nc.id ∉ Pc.map MergeItem.id := by
    rw [hnc, rel_ids T Pb Pc hE]
    intro h'; obtain ⟨x, hx, hxid⟩ := List.mem_map.mp h'
    exact hm (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxid⟩)
  have hlC : ∀ w, l = some w → w ≠ nc.id := by rw [hnc]; exact hl
  have hncO : nc.id ∉ O := hnc ▸ hnO
  rcases h with ⟨e1, e2⟩ | ⟨e, hn0 | ⟨q, hq, hqO, hqL, hb, hb'⟩⟩
  · left
    rw [farRP_insertIdx O Pb d n hd hnd hm hnO l hl, farRP_insertIdx O Pc d' nc hd' hndC hmC hncO l hlC]
    exact ⟨e1, e2⟩
  · exact Or.inr ⟨e, Or.inl hn0⟩
  · refine Or.inr ⟨e, Or.inr ⟨q, hq, hqO, (mem_ids_insertIdx Pb d n hd q).mpr (Or.inr hqL), ?_, ?_⟩⟩
    · exact beforeNext_insertIdx O Pb d n hd hnd hm hnO l hl q hqL hb
    · exact beforeNext_insertIdx O Pc d' nc hd' hndC hmC hncO l hlC q
        (rel_mem_ids T Pb Pc hE q hqL (fun h => hqO (hTO _ h))) hb'

end

theorem scan_loop_ge (items : MergeItems) (newItem : MergeItem) (left right g : Nat) :
    ∀ fuel i d s, g ≤ i → g ≤ d → g ≤ scanInsertionGap.loop items newItem left right fuel i d s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hd; simpa [scanInsertionGap.loop] using hd
  | succ f ih =>
      intro i d s hi hd
      simp only [scanInsertionGap.loop]
      cases items[i]? with
      | none => exact hd
      | some other =>
          simp only
          split
          · exact hd
          · split
            · exact hd
            · split
              · exact hd
              · apply ih _ _ _ (by omega)
                have key : ∀ (c : Prop) [Decidable c], g ≤ (if c then d else i + 1) := by
                  intro c _; by_cases hc : c
                  · rw [ite_eq_left hc]; omega
                  · rw [ite_eq_right hc]; omega
                exact key _

theorem scan_ge (items : MergeItems) (n : MergeItem) (g : Nat) : g ≤ scanInsertionGap items n g := by
  unfold scanInsertionGap; exact scan_loop_ge items n _ _ g _ g g false (Nat.le_refl _) (Nat.le_refl _)

theorem findMergeItem_fresh (L : MergeItems) (id : EventId) (h : id ∉ L.map MergeItem.id) :
    (findMergeItem L id).isSome = false := by
  cases hf : (findMergeItem L id).isSome
  · rfl
  · exfalso
    unfold findMergeItem at hf
    obtain ⟨x, hx, hb⟩ := List.find?_isSome.mp hf
    exact h (List.mem_map.mpr ⟨x, hx, (eid_beq_iff _ _).mp hb⟩)

section
variable {O T : List EventId}

/-- **One insertion on related states.** The cleared state accepts the same
    insertion, and the relation, the classes and the shape facts carry over. -/
theorem pair_insert (sb sc mb : MergeState) (H : CPrep O T sb.items)
    (hE : eraseRPs sc.items = eraseRPs (dropIds T sb.items)) (hC : PairCls O sb.items sc.items)
    (id : EventId) (hid : id ∉ O) (idx : Nat) (v : Char)
    (h : applyNewInsertion sb id idx v = some mb) :
    ∃ mc, applyNewInsertion sc id idx v = some mc ∧ mc.deletions = sc.deletions ∧
      eraseRPs mc.items = eraseRPs (dropIds T mb.items) ∧ PairCls O mb.items mc.items ∧
      ShapeFacts O T mb.items := by
  obtain ⟨g, hgap, hitems, _⟩ := applyNewInsertion_record sb mb id idx v h
  have hfresh := fresh_of_apply sb mb id idx v h
  have hnd := H.shape.nd
  generalize hPb : sb.items = Pb at H hE hC hgap hitems hfresh hnd
  generalize hPc : sc.items = Pc at hE hC
  obtain ⟨hgl, _, _, hlmem, _, hgapC, holC, _⟩ := gap_facts H hE idx g hgap
  have hscan := scan_rel H hE hC idx g hgap id v
  have hcls := newRecord_cls H hE idx g hgap
  generalize hn : newRecord Pb id v g = n at hitems hscan
  generalize hnc : newRecord Pc id v (sig T Pb g) = nc at hscan
  have hnid : n.id = id := by rw [← hn]; rfl
  have hncid : nc.id = n.id := by rw [← hnc, hnid]; rfl
  have hnol : n.originLeft = (insertOrigins Pb g).1 := by rw [← hn]; rfl
  have hnrp : n.rightParent = (insertOrigins Pb g).2 := by rw [← hn]; rfl
  have hncrp : nc.rightParent = (insertOrigins Pc (sig T Pb g)).2 := by rw [← hnc]; rfl
  have hEn : eraseRP nc = eraseRP n := by
    rw [← hn, ← hnc]; unfold eraseRP newRecord; rw [holC]
  generalize hd : scanInsertionGap Pb n g = d at hitems hscan
  have hdl : d ≤ Pb.length := by rw [← hd]; exact scanInsertionGap_le Pb n g hgl
  have hgd : g ≤ d := by rw [← hd]; exact scan_ge Pb n g
  have hdp : ∀ k o, Pb[k]? = some o → g ≤ k → o.prepareCount ≠ 0 → d ≤ k := by
    intro k o hk hgk hoc; rw [← hd]; exact scan_le_present Pb n g k o hgk hk hoc
  have hlenC := eraseRPs_length_rel T Pb Pc hE
  have hsd : sig T Pb d ≤ Pc.length := by
    rw [hlenC, ← sig_length]; exact sig_mono T Pb _ _ hdl
  have hmC : id ∉ Pc.map MergeItem.id := by
    rw [rel_ids T Pb Pc hE]
    intro h'; obtain ⟨x, hx, hxid⟩ := List.mem_map.mp h'
    exact hfresh (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxid⟩)
  refine ⟨{ sc with items := Pc.insertIdx (sig T Pb d) nc }, ?_, rfl, ?_, ?_, ?_⟩
  · rw [applyNewInsertion_eq, hPc, findMergeItem_fresh Pc id hmC]
    simp only [Bool.false_eq_true, ite_false, hgapC, Option.map_some, hnc, hscan]
  · show eraseRPs (Pc.insertIdx (sig T Pb d) nc) = eraseRPs (dropIds T mb.items)
    rw [hitems]
    unfold eraseRPs
    rw [map_insertIdx' _ _ _ _ hsd]
    have hE' : Pc.map eraseRP = (dropIds T Pb).map eraseRP := hE
    rw [hE', hEn, ← map_insertIdx' _ _ _ _ (by rw [← sig_length]; exact sig_mono T Pb _ _ hdl)]
    congr 1
    unfold dropIds
    rw [filter_insertIdx _ _ _ _ (by
      have : T.contains n.id = false := by
        cases hh : T.contains n.id
        · rfl
        · exact absurd (H.TO _ (mem_of_contains hh)) (hnid ▸ hid)
      simp [this]) hdl]
    rfl
  · rw [hitems]
    intro x hx hxO x' hx' hxid
    have hnO : n.id ∉ O := hnid ▸ hid
    have hm : n.id ∉ Pb.map MergeItem.id := hnid ▸ hfresh
    have hl : ∀ y ∈ Pb, ∀ w, y.originLeft = some w → w ≠ n.id := by
      intro y hy w hw heq; exact hm (heq ▸ H.shape.keys y hy w hw)
    rcases (List.mem_insertIdx hdl).mp hx with rfl | hxb
    · -- the new record
      rcases (List.mem_insertIdx hsd).mp hx' with rfl | hx'c
      · rw [hnol, hnrp, hncrp]
        apply cls_insertIdx hE hnd H.TO _ _ hncid hnO hm d _ hdl hsd
        · intro w hw heq; exact hm (heq ▸ hlmem w hw)
        · exact hcls
      · exfalso; exact hmC (hnid ▸ hxid ▸ List.mem_map_of_mem hx'c)
    · rcases (List.mem_insertIdx hsd).mp hx' with rfl | hx'c
      · exfalso; rw [hncid] at hxid; exact hm (hxid ▸ List.mem_map_of_mem hxb)
      · exact cls_insertIdx hE hnd H.TO _ _ hncid hnO hm d _ hdl hsd _ (hl x hxb) _ _
          (hC x hxb hxO x' hx'c hxid)
  · rw [hitems, ← hn]
    exact shape_insert H hE idx g hgap id v hid hfresh d hgd hdl hdp

end

end EgWalker
