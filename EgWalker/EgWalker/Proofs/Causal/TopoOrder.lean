import EgWalker.Proofs.Causal.ClosureSaturation
import EgWalker.Proofs.Causal.Scheduling

/-!
# Arbitrary topological orders

The replay invariants hold not only along the executable scheduler's order but
along **any** topological order of the graph's events. This module abstracts the
five scheduler facts the invariant proofs use. Later modules then state their
results for any `TopoOrder`, which is needed for schedule-independence
arguments.

No `sorry`, `admit`, or new axioms.
-/

namespace EgWalker

/-- `sch` lists events of `graph` without repeated IDs, each after all its parents. -/
structure TopoOrder (graph sch : EventGraph) : Prop where
  sub : ∀ e ∈ sch, e ∈ graph
  nodup : (sch.map Event.id).Nodup
  parents : ∀ a e b, sch = a ++ e :: b → ∀ p ∈ e.parents, ∃ x ∈ a, x.id = p

theorem topoOrder_of_schedule (graph sch : EventGraph)
    (hsch : topologicalEvents graph = some sch) : TopoOrder graph sch where
  sub := fun e he => topologicalEvents_only_input_events graph sch e hsch he
  nodup := topologicalEvents_unique_ids graph sch hsch
  parents := fun a e b hsplit p hp =>
    topologicalEvents_parents_in_prefix graph sch a b e hsch hsplit p hp

theorem topo_only_input (graph schedule : EventGraph) (event : Event)
    (htopo : TopoOrder graph schedule) (hmem : event ∈ schedule) : event ∈ graph :=
  htopo.sub event hmem

theorem topo_unique_ids (graph schedule : EventGraph) (htopo : TopoOrder graph schedule) :
    (schedule.map Event.id).Nodup := htopo.nodup

theorem topo_fresh_at_prefix (graph schedule before after : EventGraph) (event : Event)
    (htopo : TopoOrder graph schedule) (hsplit : schedule = before ++ event :: after) :
    ∀ earlier, earlier ∈ before → earlier.id ≠ event.id := by
  intro earlier he heq
  have hnd := htopo.nodup
  rw [hsplit, List.map_append, List.map_cons] at hnd
  exact (List.nodup_append.mp hnd).2.2 earlier.id (List.mem_map.mpr ⟨earlier, he, rfl⟩)
    event.id (List.mem_cons_self ..) heq

theorem topo_prefix_graph_closed (graph schedule before after : EventGraph)
    (hvalid : StructurallyValid graph) (htopo : TopoOrder graph schedule)
    (hsplit : schedule = before ++ after) :
    GraphClosedIds graph (before.map Event.id) := by
  intro ev hev hid p hp
  obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hid
  have hxG : x ∈ graph := htopo.sub x (by rw [hsplit]; exact List.mem_append_left _ hx)
  have hxe : x = ev := graph_event_eq_of_id graph hvalid.1 x ev hxG hev hxid
  subst hxe
  obtain ⟨a₁, a₂, ha⟩ := List.append_of_mem hx
  have hsplit' : schedule = a₁ ++ x :: (a₂ ++ after) := by rw [hsplit, ha]; simp
  obtain ⟨y, hy, hyid⟩ := htopo.parents a₁ x (a₂ ++ after) hsplit' p hp
  rw [ha]
  exact List.mem_map.mpr ⟨y, List.mem_append_left _ hy, hyid⟩

theorem topo_parentVersion_available (graph schedule before after : EventGraph)
    (event : Event) (hvalid : StructurallyValid graph) (htopo : TopoOrder graph schedule)
    (hsplit : schedule = before ++ event :: after) :
    (parentVersionIds graph event).all
      (fun id => before.any (fun earlier => earlier.id == id)) = true := by
  have hclosed := topo_prefix_graph_closed graph schedule before (event :: after) hvalid
    htopo hsplit
  have hfrontier : ∀ id, id ∈ event.parents → id ∈ before.map Event.id := by
    intro id hid
    obtain ⟨x, hx, hxid⟩ := htopo.parents before event after hsplit id hid
    exact List.mem_map.mpr ⟨x, hx, hxid⟩
  apply List.all_eq_true.mpr
  intro id hid
  obtain ⟨earlier, hearlier, heq⟩ := List.mem_map.mp
    (causalClosureIds_stays_in graph (before.map Event.id) event.parents hclosed hfrontier id
      (by simpa [parentVersionIds] using hid))
  exact List.any_eq_true.mpr ⟨earlier, hearlier, (eid_beq_iff _ _).mpr heq⟩

theorem topo_prepare_eq_change (graph schedule before after : EventGraph)
    (event : Event) (state : MergeState) (currentVersion : List EventId)
    (hvalid : StructurallyValid graph) (htopo : TopoOrder graph schedule)
    (hsplit : schedule = before ++ event :: after) :
    prepareForEvent state graph before currentVersion event =
      changePrepareVersion state before currentVersion (parentVersionIds graph event) := by
  have h := topo_parentVersion_available graph schedule before after event hvalid htopo hsplit
  unfold prepareForEvent
  simp [h]

/-! ## The schedule contains exactly the graph's events -/

theorem mem_schedule_iff (G sch : EventGraph) (hvalid : StructurallyValid G)
    (hs : topologicalEvents G = some sch) : ∀ e, e ∈ sch ↔ e ∈ G := by
  intro e
  constructor
  · exact topologicalEvents_only_input_events G sch e hs
  · intro he
    obtain ⟨x, hx, hxid⟩ := topologicalEvents_covers_event_id G sch e hs he
    have hxG := topologicalEvents_only_input_events G sch x hs hx
    rw [← graph_event_eq_of_id G hvalid.1 x e hxG he hxid]; exact hx

end EgWalker
