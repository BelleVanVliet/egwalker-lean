import EgWalker.Versions

namespace EgWalker

/--
Look up the causal parents of an event, if the event exists.

This is a computable building block for reconstructing an event's
causal context. Missing IDs return `none`, rather than silently
pretending that the event has no parents.
-/
def parentsOf (graph : EventGraph) (id : EventId) : Option (List EventId) :=
  (findEvent graph id).map Event.parents

/--
A single computable round of expanding a set of known event IDs with
parents of events already in that set. The result is duplicate-free
when `known` is duplicate-free.
-/
def expandParentsOnce (graph : EventGraph) (known : List EventId) : List EventId :=
  graph.foldl (fun acc event =>
    if known.contains event.id then
      event.parents.foldl (fun ids parent =>
        if ids.contains parent then ids else parent :: ids) acc
    else acc) known


private theorem executable_eventId_beq_implies_eq
    (a b : EventId) (h : (a == b) = true) : a = b := by
  cases a with
  | mk ar as =>
      cases b with
      | mk br bs =>
          change (ar == br && as == bs) = true at h
          have hr : ar = br := by
            have hb : (ar == br) = true := by
              cases heq : ar == br with
              | false =>
                  simp [heq] at h
              | true =>
                  rfl
            simpa using hb
          have hs : as = bs := by
            have hb : (as == bs) = true := by
              cases heq : as == bs with
              | false =>
                  simp [heq] at h
              | true =>
                  rfl
            simpa using hb
          subst br
          subst bs
          rfl

def normalizeVersion : List EventId → List EventId
  | [] => []
  | head :: tail =>
      let normalizedTail := normalizeVersion tail
      if normalizedTail.contains head then
        normalizedTail
      else
        head :: normalizedTail

/-- Boolean containment agrees with mathematical list membership. -/
private theorem normalize_contains_iff_mem
    (ids : List EventId) (id : EventId) :
    ids.contains id = true ↔ id ∈ ids := by
  constructor
  · intro h
    obtain ⟨found, hfound, hbeq⟩ :=
      (List.contains_iff_exists_mem_beq).mp h
    have heq : id = found :=
      executable_eventId_beq_implies_eq id found hbeq
    rw [heq]
    exact hfound
  · intro h
    apply (List.contains_iff_exists_mem_beq).mpr
    refine ⟨id, h, ?_⟩
    cases id with
    | mk replica seq =>
        change (replica == replica && seq == seq) = true
        simp

/-- Normalization removes all duplicate IDs. -/
theorem normalizeVersion_nodup
    (version : List EventId) :
    (normalizeVersion version).Nodup := by
  induction version with
  | nil =>
      simp [normalizeVersion]
  | cons head tail ih =>
      cases hb : (normalizeVersion tail).contains head with
      | true =>
          simpa [normalizeVersion, hb] using ih
      | false =>
          have hnot : head ∉ normalizeVersion tail := by
            intro hmem
            have htrue :=
              (normalize_contains_iff_mem
                (normalizeVersion tail) head).mpr hmem
            rw [hb] at htrue
            cases htrue
          have hcons :
              (head :: normalizeVersion tail).Nodup :=
            (List.nodup_cons).mpr ⟨hnot, ih⟩
          simpa [normalizeVersion, hb] using hcons

-- ============================================================
-- VM2. Normalization preserves event membership
-- ============================================================

/-- Removing duplicate IDs preserves exactly the original members. -/
theorem normalizeVersion_mem
    (version : List EventId) (id : EventId) :
    id ∈ normalizeVersion version ↔ id ∈ version := by
  induction version with
  | nil =>
      simp [normalizeVersion]
  | cons head tail ih =>
      cases hb : (normalizeVersion tail).contains head with
      | true =>
          have hhead : head ∈ normalizeVersion tail :=
            (normalize_contains_iff_mem
              (normalizeVersion tail) head).mp hb
          constructor
          · intro hm
            have ht : id ∈ normalizeVersion tail := by
              simpa [normalizeVersion, hb] using hm
            exact List.mem_cons.mpr (Or.inr (ih.mp ht))
          · intro hm
            rcases List.mem_cons.mp hm with heq | htail
            · have hi : id ∈ normalizeVersion tail := by
                simpa [heq] using hhead
              simpa [normalizeVersion, hb] using hi
            · have hi : id ∈ normalizeVersion tail :=
                ih.mpr htail
              simpa [normalizeVersion, hb] using hi
      | false =>
          constructor
          · intro hm
            have hcons :
                id ∈ head :: normalizeVersion tail := by
              simpa [normalizeVersion, hb] using hm
            rcases List.mem_cons.mp hcons with heq | ht
            · exact List.mem_cons.mpr (Or.inl heq)
            · exact List.mem_cons.mpr (Or.inr (ih.mp ht))
          · intro hm
            rcases List.mem_cons.mp hm with heq | ht
            · have hcons :
                  id ∈ head :: normalizeVersion tail :=
                List.mem_cons.mpr (Or.inl heq)
              simpa [normalizeVersion, hb] using hcons
            · have hcons :
                  id ∈ head :: normalizeVersion tail :=
                List.mem_cons.mpr (Or.inr (ih.mpr ht))
              simpa [normalizeVersion, hb] using hcons


/--
Compute the ancestors (including the frontier itself) by repeatedly
expanding known parent links. In a finite acyclic graph with valid
parent references, `graph.length` rounds suffice for every chain.

This helper is intended for executable causal-history processing,
not as a replacement for Eg-walker's prepare/effect merge logic.
-/
def causalClosureIds (graph : EventGraph) (frontier : Frontier) : List EventId :=
  normalizeVersion <|
    (List.range graph.length).foldl
      (fun known _ => expandParentsOnce graph known) frontier

end EgWalker
