import EgWalker.Proofs.Fugue.TreeOrder

/-!
# B2: structure of the Fugue-tree traversal

Generic facts about `traverseC cs` for a core list `cs` whose metadata is
described by functions `OL RP : EventId → Option EventId` and which admits a
*rank* (a strictly increasing measure from tree parent to child, bounded by
`cs.length`). For reachable states, the rank comes from causality (origins are
causal predecessors); see `InsertionStep.lean`.

* `traverse_stable`: enough fuel makes the traversal fuel-independent. In
  particular `S p := traverseC cs (cs.length + 1) p` satisfies the subtree
  equation `S_eq`.
* `ol_in_subtree`: every record `u` in the subtree of `p` has
  `originLeft u = baseOL p`, or its `originLeft` occurs strictly before `u` in that
  subtree.
* `rp_in_subtree`: a non-root record sharing the root's `originLeft` has a right
  parent inside the subtree.
* `head_ol`: the first record of a subtree shares the root's `originLeft`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

def cids (cs : List Core) : List EventId := cs.map (fun c => c.1)

/-- Hypotheses on a core list: metadata functions, unique IDs, and a rank. -/
structure TreeOK (cs : List Core) (OL RP : EventId → Option EventId) (rank : EventId → Nat) :
    Prop where
  cons : ∀ c ∈ cs, coreOL c = OL c.1 ∧ coreRP c = RP c.1
  nodup : (cids cs).Nodup
  rank_lt : ∀ x ∈ cids cs, rank x < cs.length
  rp_ok : ∀ x ∈ cids cs, ∀ r, RP x = some r → r ∈ cids cs ∧ rank r < rank x ∧ OL r = OL x
  ol_ok : ∀ x ∈ cids cs, ∀ w, OL x = some w → w ∈ cids cs ∧ rank w < rank x

section
variable {cs : List Core} {OL RP : EventId → Option EventId}

theorem mem_leftIds (hc : ∀ c ∈ cs, coreOL c = OL c.1 ∧ coreRP c = RP c.1) (r x : EventId) :
    x ∈ leftIds cs (some r) ↔ x ∈ cids cs ∧ RP x = some r := by
  unfold leftIds cids
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨hcs, hrp⟩, rfl⟩
    refine ⟨⟨c, hcs, rfl⟩, ?_⟩
    rw [← (hc c hcs).2]; exact (opt_eid_beq_iff _ _).mp hrp
  · rintro ⟨⟨c, hcs, rfl⟩, hrp⟩
    refine ⟨c, ⟨hcs, ?_⟩, rfl⟩
    rw [(hc c hcs).2]; exact (opt_eid_beq_iff _ _).mpr hrp

theorem mem_rightIds (hc : ∀ c ∈ cs, coreOL c = OL c.1 ∧ coreRP c = RP c.1)
    (p : Option EventId) (x : EventId) :
    x ∈ rightIds cs p ↔ x ∈ cids cs ∧ RP x = none ∧ OL x = p := by
  unfold rightIds cids
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨c, ⟨hcs, hrp, hol⟩, rfl⟩
    refine ⟨⟨c, hcs, rfl⟩, ?_, ?_⟩
    · rw [← (hc c hcs).2]; exact (opt_eid_beq_iff _ _).mp hrp
    · rw [← (hc c hcs).1]; exact (opt_eid_beq_iff _ _).mp hol
  · rintro ⟨⟨c, hcs, rfl⟩, hrp, hol⟩
    refine ⟨c, ⟨hcs, ?_, ?_⟩, rfl⟩
    · rw [(hc c hcs).2]; exact (opt_eid_beq_iff _ _).mpr hrp
    · rw [(hc c hcs).1]; exact (opt_eid_beq_iff _ _).mpr hol

theorem mem_sortIds (l : List EventId) (x : EventId) : x ∈ sortIds l ↔ x ∈ l :=
  (sortIds_perm_self l).mem_iff

/-- Children of `p` in the tree. -/
def IsChild (OL RP : EventId → Option EventId) (p : Option EventId) (x : EventId) : Prop :=
  (∃ r, p = some r ∧ RP x = some r) ∨ (RP x = none ∧ OL x = p)

theorem child_of_left (hc : ∀ c ∈ cs, coreOL c = OL c.1 ∧ coreRP c = RP c.1)
    (p : Option EventId) (x : EventId) (h : x ∈ sortIds (leftIds cs p)) :
    x ∈ cids cs ∧ ∃ r, p = some r ∧ RP x = some r := by
  rw [mem_sortIds] at h
  cases p with
  | none => simp [leftIds] at h
  | some r => exact ⟨((mem_leftIds hc r x).mp h).1, r, rfl, ((mem_leftIds hc r x).mp h).2⟩

theorem child_of_right (hc : ∀ c ∈ cs, coreOL c = OL c.1 ∧ coreRP c = RP c.1)
    (p : Option EventId) (x : EventId) (h : x ∈ sortIds (rightIds cs p)) :
    x ∈ cids cs ∧ RP x = none ∧ OL x = p := by
  rw [mem_sortIds] at h; exact (mem_rightIds hc p x).mp h

/-- Rank of a tree position: the root has rank 0. -/
def orank (rank : EventId → Nat) : Option EventId → Nat
  | none => 0
  | some y => rank y + 1

theorem child_rank {rank} (h : TreeOK cs OL RP rank) (p : Option EventId) (x : EventId)
    (hx : x ∈ sortIds (leftIds cs p) ∨ x ∈ sortIds (rightIds cs p)) :
    x ∈ cids cs ∧ orank rank p < orank rank (some x) ∧ orank rank (some x) ≤ cs.length := by
  rcases hx with hx | hx
  · obtain ⟨hm, r, rfl, hr⟩ := child_of_left h.cons p x hx
    have := (h.rp_ok x hm r hr).2.1
    have := h.rank_lt x hm
    exact ⟨hm, by simp [orank]; omega, by simp [orank]; omega⟩
  · obtain ⟨hm, _, hol⟩ := child_of_right h.cons p x hx
    have := h.rank_lt x hm
    refine ⟨hm, ?_, by simp [orank]; omega⟩
    cases p with
    | none => simp [orank]
    | some w =>
        have := (h.ol_ok x hm w hol).2
        simp [orank]; omega

/-- **Fuel stability.** -/
theorem traverse_stable {rank} (h : TreeOK cs OL RP rank) :
    ∀ f p, orank rank p ≤ cs.length → cs.length + 1 ≤ f + orank rank p →
      traverseC cs f p = traverseC cs (f + 1) p := by
  intro f
  induction f with
  | zero => intro p h1 h2; omega
  | succ f ih =>
      intro p h1 h2
      have key : ∀ x, x ∈ sortIds (leftIds cs p) ∨ x ∈ sortIds (rightIds cs p) →
          traverseC cs f (some x) = traverseC cs (f + 1) (some x) := by
        intro x hx
        obtain ⟨_, hlt, hle⟩ := child_rank h p x hx
        exact ih (some x) hle (by omega)
      show _ ++ _ ++ _ = _ ++ _ ++ _
      rw [flatMap_congr' _ _ _ (fun x hx => key x (Or.inl hx)),
        flatMap_congr' (sortIds (rightIds cs p)) _ _ (fun x hx => key x (Or.inr hx))]

/-- The subtree of `p`: its traversal with stable fuel. -/
def subT (cs : List Core) (p : Option EventId) : List EventId := traverseC cs (cs.length + 1) p

theorem traverse_stable_le {rank} (h : TreeOK cs OL RP rank) (p : Option EventId)
    (hp : orank rank p ≤ cs.length) :
    ∀ k f, cs.length + 1 ≤ f + orank rank p → traverseC cs (f + k) p = traverseC cs f p := by
  intro k
  induction k with
  | zero => intro f _; rfl
  | succ k ih =>
      intro f hf
      rw [← Nat.add_assoc, ← traverse_stable h (f + k) p hp (by omega), ih f hf]

/-- **The subtree equation.** -/
theorem S_eq {rank} (h : TreeOK cs OL RP rank) (p : Option EventId)
    (hp : orank rank p ≤ cs.length) :
    subT cs p = (sortIds (leftIds cs p)).flatMap (fun c => subT cs (some c)) ++ p.toList ++
      (sortIds (rightIds cs p)).flatMap (fun c => subT cs (some c)) := by
  have key : ∀ x, x ∈ sortIds (leftIds cs p) ∨ x ∈ sortIds (rightIds cs p) →
      traverseC cs cs.length (some x) = subT cs (some x) := by
    intro x hx
    obtain ⟨_, hlt, hle⟩ := child_rank h p x hx
    unfold subT
    exact traverse_stable h _ (some x) hle (by simp only [orank]; omega)
  show _ ++ _ ++ _ = _ ++ _ ++ _
  rw [flatMap_congr' _ _ _ (fun x hx => key x (Or.inl hx)),
    flatMap_congr' (sortIds (rightIds cs p)) _ _ (fun x hx => key x (Or.inr hx))]

end

/-! ## Structural facts, by induction on fuel -/

def Before (l : List EventId) (a b : EventId) : Prop := ∃ A B, l = A ++ B ∧ a ∈ A ∧ b ∈ B

theorem before_infix {l L : List EventId} {a b : EventId} (h : Before l a b) (hi : l <:+: L) :
    Before L a b := by
  obtain ⟨A, B, rfl, ha, hb⟩ := h
  obtain ⟨s, t, rfl⟩ := hi
  exact ⟨s ++ A, B ++ t, by simp, List.mem_append_right _ ha, List.mem_append_left _ hb⟩

theorem before_mem_left {l : List EventId} {a b : EventId} (h : Before l a b) : a ∈ l := by
  obtain ⟨A, B, rfl, ha, _⟩ := h; exact List.mem_append_left _ ha

def baseOL (OL : EventId → Option EventId) : Option EventId → Option EventId
  | none => none
  | some c => OL c

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}

theorem traverse_succ (f : Nat) (p : Option EventId) :
    traverseC cs (f + 1) p =
      (sortIds (leftIds cs p)).flatMap (fun c => traverseC cs f (some c)) ++ p.toList ++
        (sortIds (rightIds cs p)).flatMap (fun c => traverseC cs f (some c)) := rfl

/-- **Origin-left inside subtrees.** -/
theorem ol_in_subtree (h : TreeOK cs OL RP rank) : ∀ f p, ∀ u ∈ traverseC cs f p,
    OL u = baseOL OL p ∨ ∃ w, OL u = some w ∧ Before (traverseC cs f p) w u := by
  intro f
  induction f with
  | zero => intro p u hu; simp [traverseC] at hu
  | succ f ih =>
      intro p u hu
      rw [traverse_succ] at hu ⊢
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨a, ha, hua⟩ := List.mem_flatMap.mp hu
          obtain ⟨ham, r, rfl, hra⟩ := child_of_left h.cons p a ha
          have hinf := infix_fm_left (fun c => traverseC cs f (some c)) _
            (sortIds (rightIds cs (some r))) (some r).toList a ha
          rcases ih (some a) u hua with h1 | ⟨w, hw, hb⟩
          · left; rw [h1]; exact (h.rp_ok a ham r hra).2.2.symm
          · exact Or.inr ⟨w, hw, before_infix hb hinf⟩
        · cases p with
          | none => simp at hu
          | some c => simp at hu; subst hu; left; rfl
      · obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
        obtain ⟨_, _, hob⟩ := child_of_right h.cons p b hb
        have hinf := infix_fm_right (fun c => traverseC cs f (some c))
          (sortIds (leftIds cs p)) _ p.toList b hb
        rcases ih (some b) u hub with h1 | ⟨w, hw, hbf⟩
        · simp only [baseOL] at h1
          rw [h1, hob]
          cases p with
          | none => left; rfl
          | some c =>
              right
              refine ⟨c, rfl, _ ++ [c], _, rfl, by simp, hu⟩
        · exact Or.inr ⟨w, hw, before_infix hbf hinf⟩

/-- Records in a subtree have rank at least the root's. -/
theorem sub_rank (h : TreeOK cs OL RP rank) : ∀ f c, ∀ u ∈ traverseC cs f (some c),
    u = c ∨ (u ∈ cids cs ∧ rank c < rank u) := by
  intro f
  induction f with
  | zero => intro c u hu; simp [traverseC] at hu
  | succ f ih =>
      intro c u hu
      rw [traverse_succ] at hu
      have child : ∀ a, (a ∈ sortIds (leftIds cs (some c)) ∨ a ∈ sortIds (rightIds cs (some c))) →
          u ∈ traverseC cs f (some a) → u ∈ cids cs ∧ rank c < rank u := by
        intro a ha hua
        obtain ⟨ham, hlt, _⟩ := child_rank h (some c) a ha
        simp only [orank] at hlt
        rcases ih a u hua with rfl | ⟨hm, hr⟩
        · exact ⟨ham, by omega⟩
        · exact ⟨hm, by omega⟩
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨a, ha, hua⟩ := List.mem_flatMap.mp hu
          exact Or.inr (child a (Or.inl ha) hua)
        · simp at hu; exact Or.inl hu
      · obtain ⟨a, ha, hua⟩ := List.mem_flatMap.mp hu
        exact Or.inr (child a (Or.inr ha) hua)

/-- A record's `originLeft` has smaller rank. -/
theorem ol_rank (h : TreeOK cs OL RP rank) (c : EventId) (hc : c ∈ cids cs) (w : EventId)
    (hw : OL c = some w) : rank w < rank c := (h.ol_ok c hc w hw).2

/-- **Right parents inside subtrees.** A non-root record of `S(c)` whose
    `originLeft` equals the root's has a right parent inside `S(c)`. -/
theorem rp_in_subtree (h : TreeOK cs OL RP rank) : ∀ f c, c ∈ cids cs →
    ∀ u ∈ traverseC cs f (some c), u ≠ c → OL u = OL c →
      ∃ r, RP u = some r ∧ r ∈ traverseC cs f (some c) := by
  intro f
  induction f with
  | zero => intro c _ u hu; simp [traverseC] at hu
  | succ f ih =>
      intro c hc u hu hne hol
      have hu' := hu
      rw [traverse_succ] at hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨a, ha, hua⟩ := List.mem_flatMap.mp hu
          obtain ⟨ham, r, hr, hra⟩ := child_of_left h.cons (some c) a ha
          cases hr
          have hinf : traverseC cs f (some a) <:+: traverseC cs (f + 1) (some c) := by
            rw [traverse_succ]
            exact infix_fm_left (fun c => traverseC cs f (some c)) _ _ _ a ha
          by_cases hua' : u = a
          · subst hua'
            refine ⟨c, hra, ?_⟩
            rw [traverse_succ]; simp
          · have hola : OL u = OL a := by rw [hol]; exact (h.rp_ok a ham c hra).2.2
            obtain ⟨r, hr1, hr2⟩ := ih a ham u hua hua' hola
            exact ⟨r, hr1, hinf.subset hr2⟩
        · simp at hu; exact absurd hu hne
      · exfalso
        obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
        obtain ⟨hbm, _, hob⟩ := child_of_right h.cons (some c) b hb
        have hcb : rank c < rank b := by
          have := (child_rank h (some c) b (Or.inr hb)).2.1; simp only [orank] at this; omega
        rcases ol_in_subtree h f (some b) u hub with h1 | ⟨w, hw, hbf⟩
        · simp only [baseOL] at h1
          rw [h1, hob] at hol
          have := ol_rank h c hc c hol.symm; omega
        · rw [hw] at hol
          have hwc := ol_rank h c hc w hol.symm
          rcases sub_rank h f b w (before_mem_left hbf) with rfl | ⟨_, hbw⟩ <;> omega

/-- The first record of a subtree shares the root's `originLeft`. -/
theorem head_ol (h : TreeOK cs OL RP rank) : ∀ f p x, (traverseC cs f p).head? = some x →
    OL x = baseOL OL p := by
  intro f
  induction f with
  | zero => intro p x hx; simp [traverseC] at hx
  | succ f ih =>
      intro p x hx
      rw [traverse_succ] at hx
      cases hA : (sortIds (leftIds cs p)).flatMap (fun c => traverseC cs f (some c)) with
      | cons y ys =>
          rw [hA] at hx
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx
          subst hx
          obtain ⟨a, ha, hay⟩ := head_flatMap _ _ y (by rw [hA]; rfl)
          obtain ⟨ham, r, rfl, hra⟩ := child_of_left h.cons p a ha
          rw [ih (some a) y hay]; exact (h.rp_ok a ham r hra).2.2.symm
      | nil =>
          rw [hA, List.nil_append] at hx
          cases p with
          | some c => simp at hx; subst hx; rfl
          | none =>
              simp only [Option.toList_none, List.nil_append] at hx
              obtain ⟨b, hb, hbx⟩ := head_flatMap _ _ x hx
              obtain ⟨_, _, hob⟩ := child_of_right h.cons none b hb
              rw [ih (some b) x hbx]; exact hob

end

/-! ## Context and spine lemmas (strong induction on rank) -/

section
variable {cs : List Core} {OL RP : EventId → Option EventId} {rank : EventId → Nat}

theorem orank_le (h : TreeOK cs OL RP rank) (x : EventId) (hx : x ∈ cids cs) :
    orank rank (some x) ≤ cs.length := by
  have := h.rank_lt x hx; simp only [orank]; omega

theorem sortIds_nil : sortIds [] = [] := rfl

theorem S_none (h : TreeOK cs OL RP rank) :
    subT cs none = (sortIds (rightIds cs none)).flatMap (fun c => subT cs (some c)) := by
  rw [S_eq h none (by simp [orank])]
  simp [leftIds, sortIds_nil]

/-- **Context of a subtree.** The subtree of `x` occurs in the full traversal
    with `originLeft x` before it, and the record right after it has its
    `originLeft` before it too (or none). -/
theorem context_lemma (h : TreeOK cs OL RP rank) : ∀ k, ∀ x ∈ cids cs, rank x < k →
    ∃ Pre Post, subT cs none = Pre ++ subT cs (some x) ++ Post ∧
      (OL x = none ∨ ∃ w, OL x = some w ∧ w ∈ Pre) ∧
      (∀ z, Post.head? = some z → OL z = none ∨ ∃ w, OL z = some w ∧ w ∈ Pre) := by
  intro k
  induction k with
  | zero => intro x _ hk; omega
  | succ k ih =>
      intro x hx hk
      cases hrp : RP x with
      | some q =>
          obtain ⟨hq, hqr, hqol⟩ := h.rp_ok x hx q hrp
          obtain ⟨Pre, Post, hL, hH, hS⟩ := ih q hq (by omega)
          have hxl : x ∈ sortIds (leftIds cs (some q)) :=
            (mem_sortIds _ _).mpr ((mem_leftIds h.cons q x).mpr ⟨hx, hrp⟩)
          obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hxl
          rw [S_eq h (some q) (orank_le h q hq), hsplit] at hL
          refine ⟨Pre ++ l1.flatMap (fun c => subT cs (some c)),
            l2.flatMap (fun c => subT cs (some c)) ++ [q] ++
              (sortIds (rightIds cs (some q))).flatMap (fun c => subT cs (some c)) ++ Post,
            by rw [hL]; simp, ?_, ?_⟩
          · rw [← hqol]
            rcases hH with hH | ⟨w, hw, hwP⟩
            · exact Or.inl hH
            · exact Or.inr ⟨w, hw, List.mem_append_left _ hwP⟩
          · intro z hz
            have hzq : OL z = OL q := by
              rw [List.append_assoc, List.append_assoc] at hz
              rcases head_append_cases _ _ z hz with hz | ⟨_, hz⟩
              · obtain ⟨a, ha, haz⟩ := head_flatMap _ _ z hz
                have ham : a ∈ sortIds (leftIds cs (some q)) := by
                  rw [hsplit]; simp [ha]
                obtain ⟨hamc, r, hr, hra⟩ := child_of_left h.cons (some q) a ham
                cases hr
                rw [head_ol h _ (some a) z haz]
                exact (h.rp_ok a hamc q hra).2.2.symm
              · simp at hz; rw [hz]
            rw [hzq]
            rcases hH with hH | ⟨w, hw, hwP⟩
            · exact Or.inl (hqol ▸ hH)
            · exact Or.inr ⟨w, hqol ▸ hw, List.mem_append_left _ hwP⟩
      | none =>
          cases hol : OL x with
          | none =>
              have hxr : x ∈ sortIds (rightIds cs none) :=
                (mem_sortIds _ _).mpr ((mem_rightIds h.cons none x).mpr ⟨hx, hrp, hol⟩)
              obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hxr
              refine ⟨l1.flatMap (fun c => subT cs (some c)),
                l2.flatMap (fun c => subT cs (some c)), ?_, Or.inl rfl, ?_⟩
              · rw [S_none h, hsplit]; simp
              · intro z hz
                obtain ⟨b, hb, hbz⟩ := head_flatMap _ _ z hz
                have hbm : b ∈ sortIds (rightIds cs none) := by rw [hsplit]; simp [hb]
                obtain ⟨_, _, hob⟩ := child_of_right h.cons none b hbm
                left; rw [head_ol h _ (some b) z hbz]; exact hob
          | some w =>
              obtain ⟨hw, hwr⟩ := h.ol_ok x hx w hol
              obtain ⟨Pre, Post, hL, _, hS⟩ := ih w hw (by omega)
              have hxr : x ∈ sortIds (rightIds cs (some w)) :=
                (mem_sortIds _ _).mpr ((mem_rightIds h.cons (some w) x).mpr ⟨hx, hrp, hol⟩)
              obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hxr
              rw [S_eq h (some w) (orank_le h w hw), hsplit] at hL
              refine ⟨Pre ++ (sortIds (leftIds cs (some w))).flatMap (fun c => subT cs (some c)) ++
                  [w] ++ l1.flatMap (fun c => subT cs (some c)),
                l2.flatMap (fun c => subT cs (some c)) ++ Post, by rw [hL]; simp,
                Or.inr ⟨w, rfl, by simp⟩, ?_⟩
              intro z hz
              rcases head_append_cases _ _ z hz with hz | ⟨_, hz⟩
              · obtain ⟨b, hb, hbz⟩ := head_flatMap _ _ z hz
                have hbm : b ∈ sortIds (rightIds cs (some w)) := by rw [hsplit]; simp [hb]
                obtain ⟨_, _, hob⟩ := child_of_right h.cons (some w) b hbm
                right; exact ⟨w, by rw [head_ol h _ (some b) z hbz]; exact hob, by simp⟩
              · rcases hS z hz with h1 | ⟨w', hw', hw'P⟩
                · exact Or.inl h1
                · exact Or.inr ⟨w', hw', by simp [hw'P]⟩

/-- **Spine lemma.** Following right parents up from `x` reaches a right child
    `y` of `originLeft x`. Inside `S(y)`, the records before `S(x)` are whole
    subtrees of left children of `x`'s right-parent ancestors (all sharing
    `originLeft x`), and those ancestors come after `S(x)`. -/
theorem spine_lemma (h : TreeOK cs OL RP rank) : ∀ k, ∀ x ∈ cids cs, rank x < k →
    ∃ (y : EventId) (blocks : List (List EventId)) (Z : List EventId),
      y ∈ cids cs ∧ RP y = none ∧ OL y = OL x ∧
      subT cs (some y) = blocks.flatten ++ subT cs (some x) ++ Z ∧
      ∀ blk ∈ blocks, ∃ c s, blk = subT cs (some c) ∧ c ∈ cids cs ∧ RP c = some s ∧
        s ∈ Z ∧ OL c = OL x := by
  intro k
  induction k with
  | zero => intro x _ hk; omega
  | succ k ih =>
      intro x hx hk
      cases hrp : RP x with
      | none => exact ⟨x, [], [], hx, hrp, rfl, by simp, by simp⟩
      | some q =>
          obtain ⟨hq, hqr, hqol⟩ := h.rp_ok x hx q hrp
          obtain ⟨y, bq, Zq, hy, hyrp, hyol, hS, hblk⟩ := ih q hq (by omega)
          have hxl : x ∈ sortIds (leftIds cs (some q)) :=
            (mem_sortIds _ _).mpr ((mem_leftIds h.cons q x).mpr ⟨hx, hrp⟩)
          obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hxl
          rw [S_eq h (some q) (orank_le h q hq), hsplit] at hS
          refine ⟨y, bq ++ l1.map (fun c => subT cs (some c)),
            l2.flatMap (fun c => subT cs (some c)) ++ [q] ++
              (sortIds (rightIds cs (some q))).flatMap (fun c => subT cs (some c)) ++ Zq,
            hy, hyrp, by rw [hyol, hqol], by rw [hS]; simp [List.flatMap_def], ?_⟩
          intro blk hb
          rcases List.mem_append.mp hb with hb | hb
          · obtain ⟨c, s, h1, h2, h3, h4, h5⟩ := hblk blk hb
            exact ⟨c, s, h1, h2, h3, by simp [h4], by rw [h5, hqol]⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
            have hcm : c ∈ sortIds (leftIds cs (some q)) := by rw [hsplit]; simp [hc]
            obtain ⟨hcc, r, hr, hrc⟩ := child_of_left h.cons (some q) c hcm
            cases hr
            exact ⟨c, q, rfl, hcc, hrc, by simp, by rw [← (h.rp_ok c hcc q hrc).2.2, hqol]⟩

end

end EgWalker
