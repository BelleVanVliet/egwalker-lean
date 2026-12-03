import EgWalker.Proofs.Clearing.ClearingInsert
import EgWalker.Proofs.Clearing.InsertSequentialClearing

/-!
# Full clearing: steps that change only counts

Retreat, advance and deletion change only prepare counts and effect flags.
They keep each record's ID, origin and right parent (`k3`), on the basic and
on the cleared state alike. Since `ShapeFacts`, `Cls` and `PairCls` depend only
on these fields, such steps preserve them.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def k3 (x : MergeItem) : EventId × Option EventId × Option EventId :=
  (x.id, x.originLeft, x.rightParent)

theorem idOl_of_k3 {L1 L2 : MergeItems} (h : L1.map k3 = L2.map k3) : L1.map idOl = L2.map idOl := by
  have := congrArg (List.map (fun t : EventId × Option EventId × Option EventId => (t.1, t.2.1))) h
  simp only [List.map_map, Function.comp_def, k3] at this
  exact this

theorem ids_of_k3 {L1 L2 : MergeItems} (h : L1.map k3 = L2.map k3) :
    L1.map MergeItem.id = L2.map MergeItem.id := ids_of_idOl (idOl_of_k3 h)

/-! ## Count-only updates keep `k3` -/

theorem replace_k3 (L L' : MergeItems) (hnd : (L.map MergeItem.id).Nodup) (it y : MergeItem)
    (hit : it ∈ L) (hy : k3 y = k3 it) (h : replaceMergeItem L y = some L') : L'.map k3 = L.map k3 := by
  unfold replaceMergeItem at h
  split at h
  · cases h
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp]
    cases hb : (x.id == y.id)
    · rfl
    · simp only [ite_true]
      have hxy : x.id = y.id := (eid_beq_iff _ _).mp hb
      have hyid : y.id = it.id := congrArg Prod.fst hy
      have := eq_of_mem_nodup_ids L hnd x it hx hit (hxy.trans hyid)
      rw [hy, this]
  · cases h

theorem countOp_k3 (c : Nat → Bool) (g : Nat → Nat) (L L' : MergeItems)
    (hnd : (L.map MergeItem.id).Nodup) (id : EventId) (h : countOp c g L id = some L') :
    L'.map k3 = L.map k3 := by
  unfold countOp at h
  cases hf : findMergeItem L id with
  | none => rw [hf] at h; cases h
  | some it =>
      rw [hf] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · have hit : it ∈ L := List.mem_of_find?_eq_some hf
        exact replace_k3 L L' hnd it { it with prepareCount := g it.prepareCount } hit rfl h
      · cases h

theorem nodup_of_k3 {L1 L2 : MergeItems} (h : L1.map k3 = L2.map k3) (hnd : (L2.map MergeItem.id).Nodup) :
    (L1.map MergeItem.id).Nodup := by rw [ids_of_k3 h]; exact hnd

theorem retreatApplied_k3 (s s' : MergeState) (e : Event) (hnd : (s.items.map MergeItem.id).Nodup)
    (h : retreatAppliedEvent s e = some s') : s'.items.map k3 = s.items.map k3 := by
  unfold retreatAppliedEvent at h
  cases hop : e.op with
  | insert i v =>
      rw [hop] at h
      simp only [Option.bind_eq_bind] at h
      cases hq : retreatInsertion s.items e.id with
      | none => rw [hq] at h; cases h
      | some L =>
          rw [hq] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
          rw [← h]; rw [retreatInsertion_countOp] at hq; exact countOp_k3 _ _ _ _ hnd _ hq
  | delete j =>
      rw [hop] at h
      simp only at h
      unfold retreatRecordedDeletion at h
      cases ht : recordedDeletionTarget s e.id with
      | none => rw [ht] at h; cases h
      | some t =>
          rw [ht] at h
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          cases hq : retreatDeletion s.items t with
          | none => rw [hq] at h; cases h
          | some L =>
              rw [hq] at h; simp only [Option.bind_some, Option.some.injEq] at h
              rw [← h]; rw [retreatDeletion_countOp] at hq; exact countOp_k3 _ _ _ _ hnd _ hq

theorem advanceApplied_k3 (s s' : MergeState) (e : Event) (hnd : (s.items.map MergeItem.id).Nodup)
    (h : advanceAppliedEvent s e = some s') : s'.items.map k3 = s.items.map k3 := by
  unfold advanceAppliedEvent at h
  cases hop : e.op with
  | insert i v =>
      rw [hop] at h
      simp only [Option.bind_eq_bind] at h
      cases hq : advanceInsertion s.items e.id with
      | none => rw [hq] at h; cases h
      | some L =>
          rw [hq] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
          rw [← h]; rw [advanceInsertion_countOp] at hq; exact countOp_k3 _ _ _ _ hnd _ hq
  | delete j =>
      rw [hop] at h
      simp only at h
      unfold advanceRecordedDeletion at h
      cases ht : recordedDeletionTarget s e.id with
      | none => rw [ht] at h; cases h
      | some t =>
          rw [ht] at h
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          cases hq : advanceDeletion s.items t with
          | none => rw [hq] at h; cases h
          | some L =>
              rw [hq] at h; simp only [Option.bind_some, Option.some.injEq] at h
              rw [← h]; rw [advanceDeletion_countOp] at hq; exact countOp_k3 _ _ _ _ hnd _ hq

theorem fold_k3 (step : MergeState → Event → Option MergeState)
    (hstep : ∀ s s' e, (s.items.map MergeItem.id).Nodup → step s e = some s' →
      s'.items.map k3 = s.items.map k3) :
    ∀ (L : EventGraph) (s s' : MergeState), (s.items.map MergeItem.id).Nodup →
      L.foldlM step s = some s' → s'.items.map k3 = s.items.map k3 := by
  intro L
  induction L with
  | nil =>
      intro s s' _ h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      rw [h]
  | cons e rest ih =>
      intro s s' hnd h
      simp only [List.foldlM_cons] at h
      cases hq : step s e with
      | none => rw [hq] at h; cases h
      | some m =>
          rw [hq] at h
          have h1 := hstep s m e hnd hq
          rw [ih m s' (nodup_of_k3 h1 hnd) h, h1]

theorem changePrepareVersion_k3 (s s' : MergeState) (applied : EventGraph) (old new : List EventId)
    (hnd : (s.items.map MergeItem.id).Nodup) (h : changePrepareVersion s applied old new = some s') :
    s'.items.map k3 = s.items.map k3 := by
  unfold changePrepareVersion at h
  simp only [Option.bind_eq_bind] at h
  cases hr : (eventsToRetreat applied old new).foldlM (fun c ev => retreatAppliedEvent c ev) s with
  | none => rw [hr] at h; cases h
  | some r =>
      rw [hr] at h
      simp only [Option.bind_some] at h
      have h1 := fold_k3 _ (fun a b ev hn hh => retreatApplied_k3 a b ev hn hh) _ s r hnd hr
      have h2 := fold_k3 _ (fun a b ev hn hh => advanceApplied_k3 a b ev hn hh) _ r s'
        (nodup_of_k3 h1 hnd) h
      rw [h2, h1]

theorem applyNewDeletion_k3 (s s' : MergeState) (did : EventId) (j : Nat)
    (hnd : (s.items.map MergeItem.id).Nodup) (h : applyNewDeletion s did j = some s') :
    s'.items.map k3 = s.items.map k3 := by
  obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape s s' did j h
  rw [hitems, List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]
  cases hb : (x.id == it.id)
  · rfl
  · simp only [ite_true]
    rw [eq_of_mem_nodup_ids s.items hnd x it hx hit ((eid_beq_iff _ _).mp hb)]
    rfl

theorem normalize_k3 (L : MergeItems) (D : List RecordedDeletion) (V : List EventId) :
    (normalizeItems L D V).map k3 = L.map k3 := by
  unfold normalizeItems; rw [List.map_map]; rfl

/-! ## Congruence -/

theorem mem_of_k3 {L1 L2 : MergeItems} (h : L1.map k3 = L2.map k3) (x : MergeItem) (hx : x ∈ L2) :
    ∃ x1 ∈ L1, k3 x1 = k3 x := by
  have : k3 x ∈ L1.map k3 := by rw [h]; exact List.mem_map_of_mem hx
  exact List.mem_map.mp this

theorem getElem_of_idOl {L1 L2 : MergeItems} (h : L1.map idOl = L2.map idOl) (j : Nat) (x : MergeItem)
    (hx : L2[j]? = some x) : ∃ x1, L1[j]? = some x1 ∧ idOl x1 = idOl x := by
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, hx, Option.map_some] at this
  cases h1 : L1[j]? with
  | none => rw [h1] at this; cases this
  | some x1 => rw [h1] at this; exact ⟨x1, rfl, Option.some.inj this⟩

theorem mem_of_idOl {L1 L2 : MergeItems} (h : L1.map idOl = L2.map idOl) (x : MergeItem) (hx : x ∈ L2) :
    ∃ x1 ∈ L1, idOl x1 = idOl x := by
  have : idOl x ∈ L1.map idOl := by rw [h]; exact List.mem_map_of_mem hx
  exact List.mem_map.mp this

theorem shape_congr (O T : List EventId) {L1 L2 : MergeItems} (h : L1.map idOl = L2.map idOl)
    (H : ShapeFacts O T L1) : ShapeFacts O T L2 := by
  have hid := ids_of_idOl h
  have hla := leftAnchor_congr L1 L2 hid
  have pr : ∀ {a b : MergeItem}, idOl a = idOl b → a.id = b.id ∧ a.originLeft = b.originLeft := by
    intro a b hab; simp only [idOl, Prod.mk.injEq] at hab; exact hab
  refine ⟨by rw [← hid]; exact H.nd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxO w hw
    obtain ⟨x1, hx1, he⟩ := mem_of_idOl h x hx
    obtain ⟨e1, e2⟩ := pr he
    exact H.oldOl x1 hx1 (e1 ▸ hxO) w (e2 ▸ hw)
  · intro x hx hxO
    obtain ⟨x1, hx1, he⟩ := mem_of_idOl h x hx
    obtain ⟨e1, e2⟩ := pr he
    rw [← e2]; exact H.newOl x1 hx1 (e1 ▸ hxO)
  · intro x hx w hw
    obtain ⟨x1, hx1, he⟩ := mem_of_idOl h x hx
    obtain ⟨_, e2⟩ := pr he
    rw [← hid]; exact H.keys x1 hx1 w (e2 ▸ hw)
  · intro j x hj hxO
    obtain ⟨x1, hx1, he⟩ := getElem_of_idOl h j x hj
    obtain ⟨e1, e2⟩ := pr he
    rw [← hla, ← e2]; exact H.olBefore j x1 hx1 (e1 ▸ hxO)
  · intro j x k o hj hxO hk hoO hle
    obtain ⟨x1, hx1, he⟩ := getElem_of_idOl h j x hj
    obtain ⟨o1, ho1, heo⟩ := getElem_of_idOl h k o hk
    obtain ⟨e1, e2⟩ := pr he
    obtain ⟨e3, _⟩ := pr heo
    exact H.J j x1 k o1 hx1 (e1 ▸ hxO) ho1 (e3 ▸ hoO) (by rw [hla, e2]; exact hle)

theorem cls_congr (O : List EventId) {L1 L2 L1' L2' : MergeItems} (h : L1.map idOl = L2.map idOl)
    (h' : L1'.map idOl = L2'.map idOl) (l r r' : Option EventId) (hc : Cls O L1 L1' l r r') :
    Cls O L2 L2' l r r' := by
  rcases hc with ⟨e1, e2⟩ | ⟨e, hn0 | ⟨q, hq, hqO, hqL, hb, hb'⟩⟩
  · left; rw [← farRP_congr O L1 L2 h, ← farRP_congr O L1' L2' h']; exact ⟨e1, e2⟩
  · exact Or.inr ⟨e, Or.inl hn0⟩
  · refine Or.inr ⟨e, Or.inr ⟨q, hq, hqO, by rw [← ids_of_idOl h]; exact hqL,
      beforeNext_congr O L1 L2 h l q hb, beforeNext_congr O L1' L2' h' l q hb'⟩⟩

theorem pairCls_congr (O : List EventId) {Lb1 Lb2 Lc1 Lc2 : MergeItems} (hb : Lb1.map k3 = Lb2.map k3)
    (hc : Lc1.map k3 = Lc2.map k3) (H : PairCls O Lb1 Lc1) : PairCls O Lb2 Lc2 := by
  intro x hx hxO x' hx' hxid
  obtain ⟨x1, hx1, e1⟩ := mem_of_k3 hb x hx
  obtain ⟨x1', hx1', e1'⟩ := mem_of_k3 hc x' hx'
  simp only [k3, Prod.mk.injEq] at e1 e1'
  have := H x1 hx1 (e1.1 ▸ hxO) x1' hx1' (by rw [e1'.1, e1.1]; exact hxid)
  rw [e1.2.1, e1.2.2, e1'.2.2] at this
  exact cls_congr O (idOl_of_k3 hb) (idOl_of_k3 hc) _ _ _ this

end EgWalker
