import EgWalker.Proofs.Spec.SwapFromCanonical

/-!
# B2: the Fugue-tree traversal of record metadata

Tree interpretation of record cores: a record with `rightParent = some r` is
a *left child* of `r`; otherwise it is a *right child* of its `originLeft`
(`none` = the root). `traverseC` lists IDs in order: left children (ascending
by `eventIdLess`), the node, right children (ascending). It depends **only on
the multiset of cores** (`traverseC_perm`).

`TraversalInvariant` states that every reachable record list is its own
traversal. This is the conjecture validated by
`validation/spec_check/TreeOrderCheck.lean`; it is not proved in this module,
but later: `traversalInvariant_of_step insertionTraversalStep_holds`.
`canonical_of_traversal` proves `TraversalInvariant → CanonicalOrderLaw`, so
`TraversalInvariant → StrongListSpec egWalkerReplayTotal`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

abbrev Core := EventId × Char × Bool × Option EventId × Option EventId

def coreRP (c : Core) : Option EventId := c.2.2.2.2
def coreOL (c : Core) : Option EventId := c.2.2.2.1

/-! ## Sorting IDs -/

/-- Insert into an `eventIdLess`-sorted list. -/
def insertById (x : EventId) : List EventId → List EventId
  | [] => [x]
  | y :: ys => if eventIdLess x y then x :: y :: ys else y :: insertById x ys

def sortIds (l : List EventId) : List EventId := l.foldr insertById []

def SortedIds (l : List EventId) : Prop := l.Pairwise (fun a b => eventIdLess a b = true)

theorem mem_insertById (x z : EventId) (l : List EventId) :
    z ∈ insertById x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertById]
  | cons y ys ih =>
      unfold insertById
      split
      · simp
      · simp only [List.mem_cons, ih]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem insertById_sorted (x : EventId) (l : List EventId) (hs : SortedIds l)
    (hx : x ∉ l) : SortedIds (insertById x l) := by
  induction l with
  | nil => simp [insertById, SortedIds]
  | cons y ys ih =>
      unfold SortedIds at hs ⊢
      rw [List.pairwise_cons] at hs
      have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
      unfold insertById
      split
      · rename_i hlt
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hs⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hlt
        · exact eventIdLess_trans _ _ _ hlt (hs.1 z hz)
      · rename_i hlt
        have hyx : eventIdLess y x = true := by
          rcases eventIdLess_total x y hxy with h | h
          · exact absurd h hlt
          · exact h
        rw [List.pairwise_cons]
        refine ⟨?_, ih hs.2 (fun h => hx (List.mem_cons_of_mem _ h))⟩
        intro z hz
        rcases (mem_insertById x z ys).mp hz with rfl | hz
        · exact hyx
        · exact hs.1 z hz

theorem insertById_perm (x : EventId) (l : List EventId) : (insertById x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertById]
  | cons y ys ih =>
      unfold insertById
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortIds_perm_self (l : List EventId) : (sortIds l).Perm l := by
  induction l with
  | nil => simp [sortIds]
  | cons x l ih =>
      show (insertById x (sortIds l)).Perm (x :: l)
      exact (insertById_perm x _).trans (List.Perm.cons x ih)

theorem sortIds_sorted (l : List EventId) (hnd : l.Nodup) : SortedIds (sortIds l) := by
  induction l with
  | nil => simp [sortIds, SortedIds]
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      show SortedIds (insertById x (sortIds l))
      exact insertById_sorted x _ (ih hnd.2) (fun h => hnd.1 ((sortIds_perm_self l).mem_iff.mp h))

theorem sorted_perm_eq : ∀ (l₁ l₂ : List EventId), SortedIds l₁ → SortedIds l₂ → l₁.Perm l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ _ h; exact List.Perm.nil_eq h
  | cons a r ih =>
      intro l₂ h₁ h₂ hp
      cases l₂ with
      | nil => exact absurd hp.length_eq (by simp)
      | cons b r' =>
          unfold SortedIds at h₁ h₂
          rw [List.pairwise_cons] at h₁ h₂
          have hab : a = b := by
            apply Classical.byContradiction
            intro hne
            have ha : a ∈ r' := by
              have := hp.mem_iff.mp (List.mem_cons_self ..)
              rcases List.mem_cons.mp this with h | h
              · exact absurd h hne
              · exact h
            have hb : b ∈ r := by
              have := hp.mem_iff.mpr (List.mem_cons_self ..)
              rcases List.mem_cons.mp this with h | h
              · exact absurd h.symm hne
              · exact h
            have h1 := h₁.1 b hb
            have h2 := h₂.1 a ha
            rw [eventIdLess_asymm _ _ h1] at h2
            cases h2
          subst hab
          rw [ih r' h₁.2 h₂.2 (List.Perm.cons_inv hp)]

theorem sortIds_perm (l₁ l₂ : List EventId) (h : l₁.Perm l₂) (hnd : l₁.Nodup) :
    sortIds l₁ = sortIds l₂ :=
  sorted_perm_eq _ _ (sortIds_sorted l₁ hnd) (sortIds_sorted l₂ (h.nodup_iff.mp hnd))
    ((sortIds_perm_self l₁).trans (h.trans (sortIds_perm_self l₂).symm))

/-! ## The traversal -/

def leftIds (cs : List Core) : Option EventId → List EventId
  | none => []
  | some r => (cs.filter (fun c => coreRP c == some r)).map (fun c => c.1)

def rightIds (cs : List Core) (p : Option EventId) : List EventId :=
  (cs.filter (fun c => coreRP c == none && coreOL c == p)).map (fun c => c.1)

/-- In-order traversal of the record tree below `p`, with fuel. -/
def traverseC (cs : List Core) : Nat → Option EventId → List EventId
  | 0, _ => []
  | f + 1, p =>
      (sortIds (leftIds cs p)).flatMap (fun c => traverseC cs f (some c)) ++ p.toList ++
        (sortIds (rightIds cs p)).flatMap (fun c => traverseC cs f (some c))

theorem filter_map_nodup (cs : List Core) (hnd : (cs.map (fun c => c.1)).Nodup) (f : Core → Bool) :
    ((cs.filter f).map (fun c => c.1)).Nodup :=
  hnd.sublist ((List.filter_sublist).map _)

/-- **The traversal depends only on the multiset of cores.** -/
theorem traverseC_perm (cs₁ cs₂ : List Core) (h : cs₁.Perm cs₂)
    (hnd : (cs₁.map (fun c => c.1)).Nodup) : ∀ f p, traverseC cs₁ f p = traverseC cs₂ f p := by
  intro f
  induction f with
  | zero => intro p; rfl
  | succ f ih =>
      intro p
      have hl : sortIds (leftIds cs₁ p) = sortIds (leftIds cs₂ p) := by
        cases p with
        | none => rfl
        | some r =>
            exact sortIds_perm _ _ ((h.filter _).map _) (filter_map_nodup _ hnd _)
      have hr : sortIds (rightIds cs₁ p) = sortIds (rightIds cs₂ p) :=
        sortIds_perm _ _ ((h.filter _).map _) (filter_map_nodup _ hnd _)
      simp only [traverseC, hl, hr, ih]

/-! ## The traversal invariant and the reduction -/

/-- **The traversal invariant** (stated here, proved in `InsertionTraversal.lean`
    via `traversalInvariant_of_step insertionTraversalStep_holds`): every reachable record list is its
    own tree traversal. -/
def TraversalInvariant : Prop :=
  ∀ (G s : EventGraph) (c : ReplayContext), StructurallyValid G → TopoOrder G s →
    s.foldlM (replayOneEvent G) emptyReplayContext = some c →
    c.merge.items.map MergeItem.id =
      traverseC (c.merge.items.map itemCore) (c.merge.items.length + 1) none

/-- **`TraversalInvariant → CanonicalOrderLaw`.** -/
theorem canonical_of_traversal (hT : TraversalInvariant) : CanonicalOrderLaw := by
  intro G s₁ s₂ c₁ c₂ hvalid ht₁ ht₂ _ hr₁ hr₂ hp
  have hu₁ := unique_merge_ids_fold G s₁ emptyReplayContext c₁ empty_unique_merge_ids hr₁
  have hids₁ : (c₁.merge.items.map itemCore).map (fun c => c.1) = c₁.merge.items.map MergeItem.id := by
    rw [List.map_map]; rfl
  have hids₂ : (c₂.merge.items.map itemCore).map (fun c => c.1) = c₂.merge.items.map MergeItem.id := by
    rw [List.map_map]; rfl
  have hnd : ((c₁.merge.items.map itemCore).map (fun c => c.1)).Nodup := by rw [hids₁]; exact hu₁
  have hlen : c₁.merge.items.length = c₂.merge.items.length := by
    have := hp.length_eq; simpa using this
  have heq : c₁.merge.items.map MergeItem.id = c₂.merge.items.map MergeItem.id := by
    rw [hT G s₁ c₁ hvalid ht₁ hr₁, hT G s₂ c₂ hvalid ht₂ hr₂, hlen,
      traverseC_perm _ _ hp hnd]
  apply perm_eq_of_ids _ _ hp
  · show ((c₁.merge.items.map itemCore).map (fun c => c.1)).Nodup; exact hnd
  · show (c₁.merge.items.map itemCore).map (fun c => c.1) = (c₂.merge.items.map itemCore).map (fun c => c.1)
    rw [hids₁, hids₂, heq]

/-- **The strong list specification from the traversal invariant.** -/
theorem egWalker_strong_list_spec_of_traversal (hT : TraversalInvariant) :
    StrongListSpec egWalkerReplayTotal :=
  egWalker_strong_list_spec_of_canonical (canonical_of_traversal hT)

end EgWalker
