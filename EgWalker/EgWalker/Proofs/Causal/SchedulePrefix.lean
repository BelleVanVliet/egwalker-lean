import EgWalker.Proofs.Causal.PrepareAvailability
import EgWalker.Proofs.Causal.ReplayWitness

/-!
# B1: replaying a schedule prefix

Let `sch` be the topological schedule of a structurally valid graph `X`, and
`pre` a prefix of it. The *prefix graph* is `X` filtered to the events of
`pre`. We prove that the executable replay of the prefix graph produces exactly
the merge state reached by the full walk after processing `pre`.

Two facts are needed:

1. *The scheduler respects prefixes.* `nextReadyEvent` returns the
   `eventIdLess`-least ready event (proved via a fold invariant). Restricting
   the graph to the prefix keeps the full graph's choice, which lies in the
   prefix, as the least ready event, so the prefix graph is scheduled as `pre`.
2. *Replay depends on versions only through membership.* For each event in
   `pre`, its executable parent version computed in the prefix graph has
   the same members as in `X` (the prefix contains all its ancestors), and
   `replayOneEvent` only inspects versions with `contains`.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-! ## `eventIdLess` is a strict total order -/

theorem eventIdLess_irrefl (a : EventId) : eventIdLess a a = false := by
  cases h : eventIdLess a a
  · rfl
  · rw [eventIdLess_iff] at h; omega

theorem eventIdLess_trans (a b c : EventId) (h₁ : eventIdLess a b = true)
    (h₂ : eventIdLess b c = true) : eventIdLess a c = true := by
  rw [eventIdLess_iff] at *; omega

theorem eventIdLess_total (a b : EventId) (hne : a ≠ b) :
    eventIdLess a b = true ∨ eventIdLess b a = true := by
  rw [eventIdLess_iff, eventIdLess_iff]
  cases a with
  | mk ar as =>
    cases b with
    | mk br bs =>
      simp only at *
      by_cases hr : ar = br
      · subst hr
        have : as ≠ bs := fun h => hne (by rw [h])
        omega
      · omega

/-! ## `nextReadyEvent` returns the least ready event -/

/-- `m` is the `eventIdLess`-least event of `G` that is ready after `done`. -/
def IsMinReady (G done : EventGraph) (m : Event) : Prop :=
  m ∈ G ∧ readyAfter done m = true ∧
    ∀ e ∈ G, readyAfter done e = true → e.id ≠ m.id → eventIdLess m.id e.id = true

private def readyStep (done : EventGraph) (candidate : Option Event) (event : Event) :
    Option Event :=
  if readyAfter done event then
    match candidate with
    | none => some event
    | some old => if eventIdLess event.id old.id then some event else candidate
  else candidate

private theorem nextReadyEvent_eq_foldl (G done : EventGraph) :
    nextReadyEvent G done = G.foldl (readyStep done) none := rfl

private theorem readyStep_fold (done : EventGraph) :
    ∀ (L seen : EventGraph) (c : Option Event),
      (c = none → ∀ e ∈ seen, readyAfter done e = false) →
      (∀ m, c = some m → m ∈ seen ∧ readyAfter done m = true ∧
        ∀ e ∈ seen, readyAfter done e = true → e.id ≠ m.id →
          eventIdLess m.id e.id = true) →
      (L.foldl (readyStep done) c = none → ∀ e ∈ seen ++ L, readyAfter done e = false) ∧
      (∀ m, L.foldl (readyStep done) c = some m → m ∈ seen ++ L ∧
        readyAfter done m = true ∧ ∀ e ∈ seen ++ L, readyAfter done e = true →
          e.id ≠ m.id → eventIdLess m.id e.id = true) := by
  intro L
  induction L with
  | nil =>
      intro seen c h₁ h₂
      simp only [List.foldl_nil, List.append_nil]
      exact ⟨h₁, h₂⟩
  | cons e rest ih =>
      intro seen c h₁ h₂
      simp only [List.foldl_cons]
      have hsplit : seen ++ e :: rest = (seen ++ [e]) ++ rest := by simp
      rw [hsplit]
      apply ih (seen ++ [e]) (readyStep done c e)
      · -- none invariant
        intro hnone e' he'
        unfold readyStep at hnone
        by_cases hr : readyAfter done e = true
        · rw [ite_eq_left hr] at hnone
          cases c with
          | none => cases hnone
          | some old =>
              by_cases hl : eventIdLess e.id old.id = true <;> simp [hl] at hnone
        · rw [ite_eq_right hr] at hnone
          rcases List.mem_append.mp he' with h | h
          · exact h₁ hnone e' h
          · simp at h; subst h; simpa using hr
      · -- some invariant
        intro m hm
        unfold readyStep at hm
        by_cases hr : readyAfter done e = true
        · rw [ite_eq_left hr] at hm
          cases c with
          | none =>
              cases hm
              refine ⟨by simp, hr, ?_⟩
              intro e' he' hr' hne
              rcases List.mem_append.mp he' with h | h
              · rw [h₁ rfl e' h] at hr'; cases hr'
              · simp at h; exact absurd (by rw [h]) hne
          | some old =>
              obtain ⟨hold, hrold, hminold⟩ := h₂ old rfl
              have hm' : (if eventIdLess e.id old.id = true then some e else some old) =
                  some m := by simpa using hm
              by_cases hl : eventIdLess e.id old.id = true
              · rw [ite_eq_left hl] at hm'
                cases hm'
                clear hm
                refine ⟨by simp, hr, ?_⟩
                intro e' he' hr' hne
                rcases List.mem_append.mp he' with h | h
                · by_cases hid : e'.id = old.id
                  · rw [hid]; exact hl
                  · exact eventIdLess_trans _ _ _ hl (hminold e' h hr' hid)
                · simp at h; exact absurd (by rw [h]) hne
              · rw [ite_eq_right hl] at hm'
                cases hm'
                clear hm
                refine ⟨List.mem_append_left _ hold, hrold, ?_⟩
                intro e' he' hr' hne
                rcases List.mem_append.mp he' with h | h
                · exact hminold e' h hr' hne
                · simp at h
                  subst h
                  rcases eventIdLess_total _ _ hne with h1 | h1
                  · exact absurd h1 hl
                  · exact h1
        · rw [ite_eq_right hr] at hm
          obtain ⟨hmem, hrm, hmin⟩ := h₂ m hm
          refine ⟨List.mem_append_left _ hmem, hrm, ?_⟩
          intro e' he' hr' hne
          rcases List.mem_append.mp he' with h | h
          · exact hmin e' h hr' hne
          · simp at h; subst h; rw [hr'] at hr; exact absurd rfl hr

theorem nextReadyEvent_isMin (G done : EventGraph) (m : Event)
    (h : nextReadyEvent G done = some m) : IsMinReady G done m := by
  rw [nextReadyEvent_eq_foldl] at h
  have := (readyStep_fold done G [] none (by intro _ e he; cases he)
    (by intro m hm; cases hm)).2 m h
  simp only [List.nil_append] at this
  exact this

theorem isMinReady_unique (G done : EventGraph) (hnd : (G.map Event.id).Nodup)
    (m₁ m₂ : Event) (h₁ : IsMinReady G done m₁) (h₂ : IsMinReady G done m₂) :
    m₁ = m₂ := by
  by_cases hid : m₁.id = m₂.id
  · exact graph_event_eq_of_id G hnd m₁ m₂ h₁.1 h₂.1 hid
  · have a := h₂.2.2 m₁ h₁.1 h₁.2.1 hid
    have b := h₁.2.2 m₂ h₂.1 h₂.2.1 (fun h => hid h.symm)
    rw [eventIdLess_asymm _ _ a] at b
    cases b

theorem nextReadyEvent_of_isMin (G done : EventGraph) (hnd : (G.map Event.id).Nodup)
    (m : Event) (h : IsMinReady G done m) : nextReadyEvent G done = some m := by
  cases hn : nextReadyEvent G done with
  | none =>
      rw [nextReadyEvent_eq_foldl] at hn
      have := (readyStep_fold done G [] none (by intro _ e he; cases he)
        (by intro m hm; cases hm)).1 hn m (by simpa using h.1)
      rw [h.2.1] at this; cases this
  | some m' =>
      rw [isMinReady_unique G done hnd m' m (nextReadyEvent_isMin G done m' hn) h]

/-! ## The scheduler fold, step by step -/

/-- One scheduler tick, as in `topologicalEvents`. -/
def schedTick (G : EventGraph) (done : EventGraph) (_ : Nat) : Option EventGraph :=
  (nextReadyEvent G done).bind (fun e => some (e :: done))

theorem topologicalEvents_eq_schedTick (G : EventGraph) :
    topologicalEvents G =
      ((List.range G.length).foldlM (schedTick G) []).bind (fun r => some r.reverse) := rfl

private theorem sched_fold_forward (G : EventGraph) :
    ∀ n r, (List.range n).foldlM (schedTick G) ([] : EventGraph) = some r →
      r.length = n ∧ ∀ j m, r.reverse[j]? = some m →
        nextReadyEvent G (r.reverse.take j).reverse = some m := by
  intro n
  induction n with
  | zero =>
      intro r h
      simp at h; subst h
      simp
  | succ n ih =>
      intro r h
      rw [List.range_succ, List.foldlM_append] at h
      cases hpre : (List.range n).foldlM (schedTick G) ([] : EventGraph) with
      | none => rw [hpre] at h; exact absurd h (by simp)
      | some r' =>
          rw [hpre] at h
          simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
            List.foldlM_nil, Option.pure_def] at h
          change (schedTick G r' n).bind (fun x => some x) = some r at h
          unfold schedTick at h
          cases hm : nextReadyEvent G r' with
          | none => rw [hm] at h; exact absurd h (by simp)
          | some m₀ =>
              rw [hm] at h
              simp only [Option.bind_some, Option.some.injEq] at h
              subst h
              obtain ⟨hlen, hstep⟩ := ih r' hpre
              refine ⟨by simp [hlen], ?_⟩
              intro j m hj
              rw [List.reverse_cons] at hj ⊢
              by_cases hjn : j < r'.length
              · rw [List.getElem?_append_left (by simpa using hjn)] at hj
                rw [List.take_append_of_le_length (by simp; omega)]
                exact hstep j m hj
              · have hjeq : j = r'.length := by
                  rcases Nat.lt_or_ge r'.length j with h | h
                  · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
                  · omega
                subst hjeq
                rw [List.getElem?_append_right (by simp)] at hj
                simp at hj
                subst hj
                rw [List.take_append_of_le_length (by simp),
                  List.take_of_length_le (by simp), List.reverse_reverse]
                exact hm

private theorem sched_fold_backward (G S : EventGraph)
    (hS : ∀ j m, S[j]? = some m → nextReadyEvent G (S.take j).reverse = some m) :
    ∀ n, n ≤ S.length →
      (List.range n).foldlM (schedTick G) ([] : EventGraph) = some (S.take n).reverse := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldlM_append, ih (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
        Option.pure_def]
      have hlt : n < S.length := by omega
      have hget : S[n]? = some S[n] := List.getElem?_eq_getElem hlt
      have hnext := hS n S[n] hget
      change (schedTick G (S.take n).reverse n).bind (fun x => some x) = _
      unfold schedTick
      rw [hnext]
      simp only [Option.bind_some, Option.some.injEq]
      have htake : S.take (n + 1) = S.take n ++ [S[n]] := by
        rw [List.take_add_one, hget]; rfl
      rw [htake, List.reverse_append]
      rfl

/-! ## The prefix graph is scheduled as the prefix -/

/-- The events of `X` that belong to the schedule prefix `pre`. -/
def prefixGraph (X pre : EventGraph) : EventGraph :=
  X.filter (fun x => (pre.map Event.id).contains x.id)

theorem mem_prefixGraph (X pre : EventGraph) (x : Event) :
    x ∈ prefixGraph X pre ↔ x ∈ X ∧ x.id ∈ pre.map Event.id := by
  unfold prefixGraph; rw [List.mem_filter, contains_eq_true_iff]

theorem topologicalEvents_prefixGraph (X sch pre post : EventGraph)
    (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ post) :
    topologicalEvents (prefixGraph X pre) = some pre := by
  let P := prefixGraph X pre
  have hndX : (X.map Event.id).Nodup := hvalid.1
  have hndP : (P.map Event.id).Nodup := hndX.sublist ((List.filter_sublist).map Event.id)
  have hndSch := topologicalEvents_unique_ids X sch hsch
  have hndPre : (pre.map Event.id).Nodup := by
    rw [hsplit, List.map_append] at hndSch; exact (List.nodup_append.mp hndSch).1
  -- the full scheduler's choices
  have hsch' := hsch
  rw [topologicalEvents_eq_schedTick] at hsch'
  cases hfold : (List.range X.length).foldlM (schedTick X) ([] : EventGraph) with
  | none => rw [hfold] at hsch'; exact absurd hsch' (by simp)
  | some r =>
      rw [hfold] at hsch'
      simp only [Option.bind_some, Option.some.injEq] at hsch'
      obtain ⟨_, hstep⟩ := sched_fold_forward X X.length r hfold
      rw [hsch'] at hstep
      -- the prefix choices are also the prefix graph's choices
      have hP : ∀ j m, pre[j]? = some m →
          nextReadyEvent P (pre.take j).reverse = some m := by
        intro j m hj
        have hjlt : j < pre.length := by
          rcases Nat.lt_or_ge j pre.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hj; cases hj
        have hX := hstep j m (by rw [hsplit, List.getElem?_append_left hjlt]; exact hj)
        rw [hsplit, List.take_append_of_le_length (by omega)] at hX
        have hmin := nextReadyEvent_isMin X _ m hX
        have hmP : m ∈ P := by
          rw [mem_prefixGraph]
          refine ⟨hmin.1, List.mem_map.mpr ⟨m, List.mem_of_getElem? hj, rfl⟩⟩
        apply nextReadyEvent_of_isMin P _ hndP m
        refine ⟨hmP, hmin.2.1, ?_⟩
        intro e he hr hne
        exact hmin.2.2 e ((mem_prefixGraph X pre e).mp he).1 hr hne
      have hlen : P.length = pre.length := by
        have hperm : (P.map Event.id).Perm (pre.map Event.id) := by
          rw [List.perm_ext_iff_of_nodup hndP hndPre]
          intro a
          constructor
          · intro ha
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            exact ((mem_prefixGraph X pre x).mp hx).2
          · intro ha
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            have hxX : x ∈ X := topologicalEvents_only_input_events X sch x hsch
              (by rw [hsplit]; exact List.mem_append_left _ hx)
            exact List.mem_map.mpr ⟨x, (mem_prefixGraph X pre x).mpr
              ⟨hxX, List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩
        have := hperm.length_eq
        simpa using this
      have hback := sched_fold_backward P pre hP pre.length (Nat.le_refl _)
      rw [List.take_length] at hback
      show topologicalEvents P = some pre
      rw [topologicalEvents_eq_schedTick, hlen, hback]
      simp

/-! ## Replay depends on versions only through membership -/

theorem all_congr_verEq (l₁ l₂ : List EventId) (h : VerEq l₁ l₂) (f : EventId → Bool) :
    l₁.all f = l₂.all f := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro hall x hx
    exact hall x ((contains_eq_true_iff _ _).mp (by rw [h x]; exact (contains_eq_true_iff _ _).mpr hx))
  · intro hall x hx
    exact hall x ((contains_eq_true_iff _ _).mp (by rw [← h x]; exact (contains_eq_true_iff _ _).mpr hx))

theorem changePrepareVersion_congr (s : MergeState) (applied : EventGraph)
    (V₁ V₂ W₁ W₂ : List EventId) (hV : VerEq V₁ V₂) (hW : VerEq W₁ W₂) :
    changePrepareVersion s applied V₁ W₁ = changePrepareVersion s applied V₂ W₂ := by
  have hR : eventsToRetreat applied V₁ W₁ = eventsToRetreat applied V₂ W₂ := by
    unfold eventsToRetreat
    congr 1
    apply List.filter_congr
    intro x _; rw [hV x.id, hW x.id]
  have hA : eventsToAdvance applied V₁ W₁ = eventsToAdvance applied V₂ W₂ := by
    unfold eventsToAdvance
    apply List.filter_congr
    intro x _; rw [hV x.id, hW x.id]
  unfold changePrepareVersion
  rw [hR, hA]

theorem prepareForEvent_congr (s : MergeState) (G₁ G₂ applied : EventGraph)
    (V₁ V₂ : List EventId) (e : Event) (hV : VerEq V₁ V₂)
    (hW : VerEq (parentVersionIds G₁ e) (parentVersionIds G₂ e)) :
    prepareForEvent s G₁ applied V₁ e = prepareForEvent s G₂ applied V₂ e := by
  unfold prepareForEvent
  dsimp only
  rw [all_congr_verEq _ _ hW, changePrepareVersion_congr s applied V₁ V₂ _ _ hV hW]

/-- Contexts that agree up to the list representation of the version. -/
def CtxRel (c₁ c₂ : ReplayContext) : Prop :=
  c₁.merge = c₂.merge ∧ c₁.applied = c₂.applied ∧ VerEq c₁.prepareVersion c₂.prepareVersion

theorem replayOneEvent_congr (G₁ G₂ : EventGraph) (c₁ c₂ c₁' : ReplayContext) (e : Event)
    (hrel : CtxRel c₁ c₂)
    (hW : VerEq (parentVersionIds G₁ e) (parentVersionIds G₂ e))
    (hrun : replayOneEvent G₁ c₁ e = some c₁') :
    ∃ c₂', replayOneEvent G₂ c₂ e = some c₂' ∧ CtxRel c₁' c₂' := by
  obtain ⟨prepared, merged, hprep, happ, hout⟩ :=
    (replayOneEvent_iff_witness G₁ c₁ c₁' e).mp hrun
  obtain ⟨hm, ha, hv⟩ := hrel
  have hprep₂ : prepareForEvent c₂.merge G₂ c₂.applied c₂.prepareVersion e = some prepared := by
    rw [← hm, ← ha, ← prepareForEvent_congr c₁.merge G₁ G₂ c₁.applied _ _ e hv hW]
    exact hprep
  refine ⟨{ merge := merged, applied := c₂.applied ++ [e],
            prepareVersion := e.id :: parentVersionIds G₂ e }, ?_, ?_⟩
  · unfold replayOneEvent
    simp [hprep₂, happ]
  · rw [hout]
    refine ⟨rfl, by simp [ha], ?_⟩
    intro y
    rw [contains_cons_eid, contains_cons_eid, hW y]

theorem replayFold_congr (G₁ G₂ : EventGraph) :
    ∀ (L : EventGraph) (c₁ c₂ c₁' : ReplayContext),
      (∀ e ∈ L, VerEq (parentVersionIds G₁ e) (parentVersionIds G₂ e)) →
      CtxRel c₁ c₂ → L.foldlM (replayOneEvent G₁) c₁ = some c₁' →
      ∃ c₂', L.foldlM (replayOneEvent G₂) c₂ = some c₂' ∧ CtxRel c₁' c₂' := by
  intro L
  induction L with
  | nil =>
      intro c₁ c₂ c₁' _ hrel h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨c₂, rfl, hrel⟩
  | cons e rest ih =>
      intro c₁ c₂ c₁' hW hrel h
      simp only [List.foldlM_cons] at h
      cases hs : replayOneEvent G₁ c₁ e with
      | none => simp [hs] at h
      | some m₁ =>
          rw [hs] at h
          change rest.foldlM (replayOneEvent G₁) m₁ = some c₁' at h
          obtain ⟨m₂, hm₂, hrel'⟩ := replayOneEvent_congr G₁ G₂ c₁ c₂ m₁ e hrel
            (hW e (List.mem_cons_self ..)) hs
          obtain ⟨c₂', h₂, hrel''⟩ := ih m₁ m₂ c₁'
            (fun e' he' => hW e' (List.mem_cons_of_mem _ he')) hrel' h
          refine ⟨c₂', ?_, hrel''⟩
          simp only [List.foldlM_cons, hm₂]
          exact h₂

/-! ## Parent versions agree inside the prefix graph -/

theorem prefixGraph_validParents (X sch pre post : EventGraph)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ post)
    (hvalid : StructurallyValid X) : ValidParents (prefixGraph X pre) := by
  intro ev hev p hp
  obtain ⟨hevX, hevId⟩ := (mem_prefixGraph X pre ev).mp hev
  obtain ⟨evp, hevp, hevpid⟩ := List.mem_map.mp hevId
  have hevpX : evp ∈ X := topologicalEvents_only_input_events X sch evp hsch
    (by rw [hsplit]; exact List.mem_append_left _ hevp)
  have heq : evp = ev := graph_event_eq_of_id X hvalid.1 evp ev hevpX hevX hevpid
  subst heq
  obtain ⟨a, b, hab⟩ := List.append_of_mem hevp
  have hsplit' : sch = a ++ evp :: (b ++ post) := by rw [hsplit, hab]; simp
  obtain ⟨earlier, hearlier, hid⟩ :=
    topologicalEvents_parents_in_prefix X sch a (b ++ post) evp hsch hsplit' p hp
  have hearlierPre : earlier ∈ pre := by rw [hab]; exact List.mem_append_left _ hearlier
  have hearlierX : earlier ∈ X := topologicalEvents_only_input_events X sch earlier hsch
    (by rw [hsplit]; exact List.mem_append_left _ hearlierPre)
  exact ⟨earlier, (mem_prefixGraph X pre earlier).mpr
    ⟨hearlierX, List.mem_map.mpr ⟨earlier, hearlierPre, rfl⟩⟩, hid⟩

theorem prefixGraph_parentVersion_verEq (X sch pre post : EventGraph)
    (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ post)
    (e : Event) (he : e ∈ pre) :
    VerEq (parentVersionIds (prefixGraph X pre) e) (parentVersionIds X e) := by
  have hvpP := prefixGraph_validParents X sch pre post hsch hsplit hvalid
  have hsub : ∀ x ∈ prefixGraph X pre, x ∈ X := fun x hx => ((mem_prefixGraph X pre x).mp hx).1
  obtain ⟨a, b, hab⟩ := List.append_of_mem he
  have hsplit' : sch = a ++ e :: (b ++ post) := by rw [hsplit, hab]; simp
  have hbefore : ∀ y ∈ parentVersionIds X e, y ∈ pre.map Event.id := by
    have hall := topologicalEvents_parentVersion_available X sch a (b ++ post) e hvalid
      hsch hsplit'
    intro y hy
    obtain ⟨earlier, hearlier, hbeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    rw [hab]
    exact List.mem_map.mpr ⟨earlier, List.mem_append_left _ hearlier,
      (eid_beq_iff _ _).mp hbeq⟩
  have hcontains : ∀ ev ∈ X, InVersion X e.parents ev.id → ev ∈ prefixGraph X pre := by
    intro ev hev hin
    rw [inVersion_iff_mem_closure X hvalid.2.1] at hin
    exact (mem_prefixGraph X pre ev).mpr ⟨hev, hbefore ev.id hin⟩
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [contains_eq_true_iff, contains_eq_true_iff]
  unfold parentVersionIds
  rw [← inVersion_iff_mem_closure _ hvpP, ← inVersion_iff_mem_closure X hvalid.2.1]
  constructor
  · rintro (h | ⟨tip, htip, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨tip, htip, happensBefore_mono _ X hsub y tip hb⟩
  · rintro (h | ⟨tip, htip, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨tip, htip, happensBefore_transfer X _ e.parents hcontains y tip hb
        (Or.inl htip)⟩

/-! ## B1 -/

/-- **B1 (schedule-prefix restriction).** Replaying the prefix graph of a
    schedule prefix yields exactly the merge state that the full walk reaches
    after that prefix. -/
theorem replay_prefixGraph (X sch pre post : EventGraph) (ctx : ReplayContext)
    (hvalid : StructurallyValid X)
    (hsch : topologicalEvents X = some sch) (hsplit : sch = pre ++ post)
    (hrun : pre.foldlM (replayOneEvent X) emptyReplayContext = some ctx) :
    replayEgWalkerState (prefixGraph X pre) = some ctx.merge := by
  have htop := topologicalEvents_prefixGraph X sch pre post hvalid hsch hsplit
  obtain ⟨c₂, hc₂, hrel⟩ := replayFold_congr X (prefixGraph X pre) pre
    emptyReplayContext emptyReplayContext ctx
    (fun e he => fun y => (prefixGraph_parentVersion_verEq X sch pre post hvalid hsch
      hsplit e he y).symm)
    ⟨rfl, rfl, fun _ => rfl⟩ hrun
  unfold replayEgWalkerState
  rw [htop]
  simp [hc₂, hrel.1]

end EgWalker
