import EgWalker.Proofs.Fugue.TraversalStep
import EgWalker.Proofs.Fugue.TreeStructure

/-!
# B2: reachable record lists satisfy the tree hypotheses

For a state reached along a topological order:

* `keys_prefix`: every record's `originLeft` and `rightParent` are IDs of
  records, and a record's right parent has the same `originLeft` as the record
  (the conditional right-parent rule). Proved by induction over the order.
* `prefix_induction`: a generic step-induction principle over topological prefixes.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- Generic induction over the prefixes of a topological order. -/
theorem prefix_induction (Q : ReplayContext → Prop) (G s : EventGraph)
    (h0 : Q emptyReplayContext)
    (hstep : ∀ pre post e ctx ctx', s = pre ++ e :: post →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx → Q ctx →
      replayOneEvent G ctx e = some ctx' → Q ctx') :
    ∀ n, n ≤ s.length → ∀ c', (s.take n).foldlM (replayOneEvent G) emptyReplayContext = some c' →
      Q c' := by
  intro n
  induction n with
  | zero =>
      intro _ c' h
      simp only [List.take_zero, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact h0
  | succ n ih =>
      intro hn c' h
      have hlt : n < s.length := by omega
      let e := s[n]
      have hsplit : s = s.take n ++ e :: s.drop (n + 1) := by simp [e]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.foldlM_append] at h
      cases h0' : (s.take n).foldlM (replayOneEvent G) emptyReplayContext with
      | none => rw [h0'] at h; simp at h
      | some c₀ =>
          rw [h0'] at h
          have hst : replayOneEvent G c₀ e = some c' := by
            simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
              List.foldlM_nil] at h
            cases hs : replayOneEvent G c₀ e with
            | none => rw [hs] at h; simp at h
            | some x => rw [hs] at h; simp at h; rw [h]
          exact hstep _ _ e c₀ c' hsplit h0' (ih (by omega) c₀ h0') hst

theorem prefix_induction' (Q : ReplayContext → Prop) (G s pre post : EventGraph) (e : Event)
    (ctx : ReplayContext) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx)
    (h0 : Q emptyReplayContext)
    (hstep : ∀ pre post e ctx ctx', s = pre ++ e :: post →
      pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx → Q ctx →
      replayOneEvent G ctx e = some ctx' → Q ctx') : Q ctx := by
  have hpre : s.take pre.length = pre := by rw [hs]; simp
  exact prefix_induction Q G s h0 hstep pre.length (by rw [hs]; simp only [List.length_append, List.length_cons]; omega) ctx (by rw [hpre]; exact hr)

/-! ## The key invariant -/

abbrev Key := EventId × Option EventId × Option EventId

def keysOf (items : MergeItems) : List Key := (items.map itemCore).map treeKey

def KeysOK (ks : List Key) : Prop :=
  ∀ k ∈ ks, (∀ w, k.2.1 = some w → ∃ k' ∈ ks, k'.1 = w) ∧
    (∀ r, k.2.2 = some r → ∃ k' ∈ ks, k'.1 = r ∧ k'.2.1 = k.2.1)

theorem mem_keysOf (items : MergeItems) (k : Key) :
    k ∈ keysOf items ↔ ∃ x ∈ items, (x.id, x.originLeft, x.rightParent) = k := by
  unfold keysOf; rw [List.map_map]; simp [treeKey, itemCore, coreOL, coreRP]

theorem keysOf_stepState (G : EventGraph) (ctx : ReplayContext) (e : Event) :
    keysOf (stepState G ctx e).items = keysOf ctx.merge.items := by
  unfold keysOf stepState; rw [core_normalize]

theorem keysOK_insert (S : MergeItems) (d : Nat) (n : MergeItem) (hd : d ≤ S.length)
    (hS : KeysOK (keysOf S))
    (hl : ∀ w, n.originLeft = some w → ∃ y ∈ S, y.id = w)
    (hr : ∀ r, n.rightParent = some r → ∃ y ∈ S, y.id = r ∧ y.originLeft = n.originLeft) :
    KeysOK (keysOf (S.insertIdx d n)) := by
  rw [insertIdx_take_drop S d n hd]
  have hmem : ∀ y, y ∈ S → y ∈ S.take d ++ n :: S.drop d := by
    intro y hy
    rw [← List.take_append_drop d S] at hy
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hmem' : ∀ y, y ∈ S.take d ++ n :: S.drop d → y = n ∨ y ∈ S := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact Or.inr (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_drop h)
  intro k hk
  obtain ⟨x, hx, rfl⟩ := (mem_keysOf _ _).mp hk
  rcases hmem' x hx with rfl | hx
  · refine ⟨fun w hw => ?_, fun r hr' => ?_⟩
    · obtain ⟨y, hy, hyid⟩ := hl w hw
      exact ⟨_, (mem_keysOf _ _).mpr ⟨y, hmem y hy, rfl⟩, hyid⟩
    · obtain ⟨y, hy, hyid, hyol⟩ := hr r hr'
      exact ⟨_, (mem_keysOf _ _).mpr ⟨y, hmem y hy, rfl⟩, hyid, hyol⟩
  · obtain ⟨h1, h2⟩ := hS _ ((mem_keysOf _ _).mpr ⟨x, hx, rfl⟩)
    refine ⟨fun w hw => ?_, fun r hr' => ?_⟩
    · obtain ⟨k', hk', hk'1⟩ := h1 w hw
      obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
      exact ⟨_, (mem_keysOf _ _).mpr ⟨y, hmem y hy, rfl⟩, hk'1⟩
    · obtain ⟨k', hk', hk'1, hk'2⟩ := h2 r hr'
      obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
      exact ⟨_, (mem_keysOf _ _).mpr ⟨y, hmem y hy, rfl⟩, hk'1, hk'2⟩

theorem insertionRightParent_spec (items : MergeItems) (start : Nat) (left : Option EventId)
    (r : EventId) (h : insertionRightParent items start left = some r) :
    ∃ y ∈ items, y.id = r ∧ y.originLeft = left := by
  unfold insertionRightParent at h
  cases hf : firstPresentAfter items start with
  | none => rw [hf] at h; cases h
  | some y =>
      rw [hf] at h
      have hy : y ∈ items := by
        unfold firstPresentAfter at hf
        exact List.mem_of_mem_drop (List.mem_of_find?_eq_some hf)
      cases hb : (y.originLeft == left) with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h; subst h
          exact ⟨y, hy, rfl, (opt_eid_beq_iff _ _).mp hb⟩

/-- One replay step preserves the key invariant. -/
theorem keys_step (G s : EventGraph) (hvalid : StructurallyValid G) (ht : TopoOrder G s) :
    ∀ pre' post' e' (c c' : ReplayContext), s = pre' ++ e' :: post' →
      pre'.foldlM (replayOneEvent G) emptyReplayContext = some c →
      KeysOK (keysOf c.merge.items) → replayOneEvent G c e' = some c' →
      KeysOK (keysOf c'.merge.items) := by
    intro pre' post' e' c c' hs' hr' hK hstep
    have hm := walk_step_forward G s pre' post' e' c c' hvalid ht hs' hr' hstep
    have hK' : KeysOK (keysOf (stepState G c e').items) := by rw [keysOf_stepState]; exact hK
    cases hop : e'.op with
    | delete j =>
        have hm' : applyNewDeletion (stepState G c e') e'.id j = some c'.merge := by
          simpa [applyNewEvent, hop] using hm
        obtain ⟨it, hit, _, hitems, _⟩ := applyNewDeletion_shape _ _ e'.id j hm'
        have hu : UniqueMergeIds c.merge.items :=
          unique_merge_ids_fold G pre' emptyReplayContext c empty_unique_merge_ids hr'
        have huS : UniqueMergeIds (stepState G c e').items := by
          unfold UniqueMergeIds stepState normalizeItems; rw [List.map_map]; exact hu
        have : keysOf c'.merge.items = keysOf (stepState G c e').items := by
          unfold keysOf
          rw [hitems, core_del_replace _ huS it hit, List.map_map]
          apply List.map_congr_left
          intro x _
          simp only [Function.comp, treeKey, coreOL, coreRP, coreSetEff]
          split <;> rfl
        rw [this]; exact hK'
    | insert i v =>
        have hm' : applyNewInsertion (stepState G c e') e'.id i v = some c'.merge := by
          simpa [applyNewEvent, hop] using hm
        obtain ⟨gap, hgap, hitems, _⟩ := applyNewInsertion_record _ _ _ _ _ hm'
        rw [hitems]
        have hgle := (prepareGapIndex_spec _ _ _ hgap).1
        apply keysOK_insert _ _ _ (scanInsertionGap_le _ _ _ hgle) hK'
        · intro w hw
          simp only [newRecord, insertOrigins] at hw
          split at hw
          · cases hw
          · cases hy : (stepState G c e').items[gap - 1]? with
            | none => rw [hy] at hw; cases hw
            | some y =>
                rw [hy] at hw; cases hw
                exact ⟨y, List.mem_of_getElem? hy, rfl⟩
        · intro r hr2
          exact insertionRightParent_spec _ _ _ r hr2

/-- **Origins are present, and right parents share `originLeft`.** -/
theorem keys_prefix (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    KeysOK (keysOf ctx.merge.items) :=
  prefix_induction' (fun c => KeysOK (keysOf c.merge.items)) G s pre post e ctx hs hr
    (by intro k hk; simp [keysOf, emptyReplayContext, emptyMergeState] at hk)
    (keys_step G s hvalid ht)

/-- The key invariant after replaying the whole order. -/
theorem keys_all (G s : EventGraph) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s)
    (hr : s.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    KeysOK (keysOf ctx.merge.items) :=
  prefix_induction (fun c => KeysOK (keysOf c.merge.items)) G s
    (by intro k hk; simp [keysOf, emptyReplayContext, emptyMergeState] at hk)
    (keys_step G s hvalid ht) s.length (Nat.le_refl _) ctx (by rw [List.take_length]; exact hr)

/-! ## Lookup functions and the causal rank -/

def itemOf (P : MergeItems) (x : EventId) : MergeItem :=
  match P.find? (fun it => it.id == x) with
  | some it => it
  | none => { id := x, value := ' ', prepareCount := 0, effectVisible := false }

theorem itemOf_mem (P : MergeItems) (hnd : (P.map MergeItem.id).Nodup) (it : MergeItem)
    (hit : it ∈ P) : itemOf P it.id = it := by
  unfold itemOf
  cases hf : P.find? (fun y => y.id == it.id) with
  | none =>
      exact absurd ((eid_beq_iff _ _).mpr rfl) (List.find?_eq_none.mp hf it hit)
  | some y =>
      simp only
      have hb := List.find?_some hf
      exact nodup_map_inj MergeItem.id P hnd y (List.mem_of_find?_eq_some hf) it hit
        ((eid_beq_iff _ _).mp hb)

def OLf (P : MergeItems) (x : EventId) : Option EventId := (itemOf P x).originLeft
def RPf (P : MergeItems) (x : EventId) : Option EventId := (itemOf P x).rightParent

theorem cids_core (P : MergeItems) : cids (P.map itemCore) = P.map MergeItem.id := by
  unfold cids; rw [List.map_map]; rfl

def rankOf (P : MergeItems) (idx : EventId → Nat) (x : EventId) : Nat :=
  (P.filter (fun y => decide (idx y.id < idx x))).length

/-- **The tree hypotheses for a record list**, from the key invariant and any
    index function that decreases from a record to its origins. -/
theorem treeOK_of (P : MergeItems) (hnd : (P.map MergeItem.id).Nodup) (hK : KeysOK (keysOf P))
    (idx : EventId → Nat)
    (hidx : ∀ x ∈ P, ∀ o, (x.originLeft = some o ∨ x.rightParent = some o) → idx o < idx x.id) :
    TreeOK (P.map itemCore) (OLf P) (RPf P) (rankOf P idx) where
  cons := by
    intro c hc
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hc
    show it.originLeft = (itemOf P it.id).originLeft ∧ it.rightParent = (itemOf P it.id).rightParent
    rw [itemOf_mem P hnd it hit]; exact ⟨rfl, rfl⟩
  nodup := by rw [cids_core]; exact hnd
  rank_lt := by
    intro x hx
    rw [cids_core] at hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨it, hit, by simp⟩
  rp_ok := by
    intro x hx r hr
    rw [cids_core] at hx ⊢
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    simp only [RPf, itemOf_mem P hnd it hit] at hr
    obtain ⟨_, h2⟩ := hK _ ((mem_keysOf _ _).mpr ⟨it, hit, rfl⟩)
    obtain ⟨k', hk', hk'1, hk'2⟩ := h2 r hr
    obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
    simp only at hk'1 hk'2
    subst hk'1
    have hlt := hidx it hit y.id (Or.inr hr)
    refine ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
    · apply filter_len_strict _ _ P
      · intro a _ ha; simp at ha ⊢; omega
      · exact ⟨y, hy, by simp [hlt], by simp⟩
    · simp only [OLf, itemOf_mem P hnd it hit, itemOf_mem P hnd y hy]; exact hk'2
  ol_ok := by
    intro x hx w hw
    rw [cids_core] at hx ⊢
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    simp only [OLf, itemOf_mem P hnd it hit] at hw
    obtain ⟨h1, _⟩ := hK _ ((mem_keysOf _ _).mpr ⟨it, hit, rfl⟩)
    obtain ⟨k', hk', hk'1⟩ := h1 w hw
    obtain ⟨y, hy, rfl⟩ := (mem_keysOf _ _).mp hk'
    simp only at hk'1
    subst hk'1
    have hlt := hidx it hit y.id (Or.inl hw)
    refine ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    apply filter_len_strict _ _ P
    · intro a _ ha; simp at ha ⊢; omega
    · exact ⟨y, hy, by simp [hlt], by simp⟩

/-! ## Schedule positions -/

def posIn : List EventId → EventId → Nat
  | [], _ => 0
  | a :: L, x => if a = x then 0 else posIn L x + 1

theorem posIn_mem : ∀ (A R : List EventId) (x : EventId), x ∈ A → posIn (A ++ R) x < A.length := by
  intro A
  induction A with
  | nil => intro R x h; simp at h
  | cons a A ih =>
      intro R x h
      simp only [List.cons_append, posIn, List.length_cons]
      by_cases hax : a = x
      · simp [hax]
      · rw [ite_eq_right hax]
        have := ih R x ((List.mem_cons.mp h).resolve_left (fun h' => hax h'.symm))
        omega

theorem posIn_not_mem : ∀ (A R : List EventId) (x : EventId), x ∉ A →
    posIn (A ++ R) x = A.length + posIn R x := by
  intro A
  induction A with
  | nil => intro R x _; simp
  | cons a A ih =>
      intro R x h
      simp only [List.cons_append, posIn, List.length_cons]
      have hax : a ≠ x := fun h' => h (h' ▸ List.mem_cons_self ..)
      rw [ite_eq_right hax, ih R x (fun h' => h (List.mem_cons_of_mem _ h'))]
      omega

theorem posIn_self (B : List EventId) (y : EventId) : posIn (y :: B) y = 0 := by simp [posIn]

/-- Origins come earlier in the schedule. -/
theorem origins_earlier_gen (G s pre post : EventGraph) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    ∀ x ∈ ctx.merge.items, ∀ o, (x.originLeft = some o ∨ x.rightParent = some o) →
      posIn (s.map Event.id) o < posIn (s.map Event.id) x.id := by
  have ho := originsCausal_prefix G s hvalid ht pre [] post emptyReplayContext ctx
    (by rw [hs]; simp) rfl (walkInvariant_empty G)
    (by intro x hx; simp [emptyReplayContext, emptyMergeState] at hx) hr
  have happ : ctx.applied = pre := (replayFold_prefix_shape G pre ctx hr).1
  intro x hx o hor
  obtain ⟨e', he', heid, hl, hrp⟩ := ho x hx
  rw [happ] at he'
  have hoV : o ∈ parentVersionIds G e' := by
    rcases hor with h | h
    · exact hl o h
    · exact hrp o h
  obtain ⟨a, b, hab⟩ := List.append_of_mem he'
  have hs' : s = a ++ e' :: (b ++ post) := by rw [hs, hab]; simp
  have havail := topo_parentVersion_available G s a (b ++ post) e' hvalid ht hs'
  have hoa : o ∈ a.map Event.id := by
    obtain ⟨y, hy, hyid⟩ := List.any_eq_true.mp (List.all_eq_true.mp havail o hoV)
    exact List.mem_map.mpr ⟨y, hy, (eid_beq_iff _ _).mp hyid⟩
  have hnd := ht.nodup
  rw [hs'] at hnd ⊢
  simp only [List.map_append, List.map_cons] at hnd ⊢
  have hnotin : e'.id ∉ a.map Event.id := by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_cons_self ..) rfl
  rw [← heid, posIn_not_mem _ _ _ hnotin, posIn_self]
  have := posIn_mem (a.map Event.id) (e'.id :: (b.map Event.id ++ post.map Event.id)) o hoa
  omega

theorem origins_earlier (G s pre post : EventGraph) (e : Event) (ctx : ReplayContext)
    (hvalid : StructurallyValid G) (ht : TopoOrder G s) (hs : s = pre ++ e :: post)
    (hr : pre.foldlM (replayOneEvent G) emptyReplayContext = some ctx) :
    ∀ x ∈ ctx.merge.items, ∀ o, (x.originLeft = some o ∨ x.rightParent = some o) →
      posIn (s.map Event.id) o < posIn (s.map Event.id) x.id :=
  origins_earlier_gen G s pre (e :: post) ctx hvalid ht hs hr

end EgWalker
