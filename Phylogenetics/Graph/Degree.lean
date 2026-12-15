module

public import Phylogenetics.Graph.Connectivity

/-!
# Indegree and outdegree in directed multigraphs

## Main results

* `indegree_eq_zero_iff`, `one_le_indegree_iff`, `indegree_eq_one_iff`, `outdegree_eq_one_iff`: small
  degrees in terms of the arcs.
* `indegree_eq_card_filter`, `outdegree_eq_card_filter`, `indegree_eq_card_of_forall_iff`,
  `outdegree_eq_card_of_forall_iff`: degrees as counts of arcs, for computing them on examples.
-/

@[expose] public section

namespace Phylogenetics.DirectedMultigraph

variable {V E : Type*} (G : DirectedMultigraph V E)

theorem indegree_eq_zero_iff [Finite E] (v : V) : G.indegree v = 0 ↔ ∀ e, G.target e ≠ v := by
  rw [indegree, Set.ncard_eq_zero]
  exact Set.eq_empty_iff_forall_notMem

theorem one_le_indegree_iff [Finite E] (v : V) : 1 ≤ G.indegree v ↔ ∃ e, G.target e = v := by
  rw [Nat.one_le_iff_ne_zero, Ne, indegree_eq_zero_iff]
  push Not
  exact Iff.rfl

theorem indegree_eq_one_iff (v : V) : G.indegree v = 1 ↔ ∃ e, ∀ f, G.target f = v ↔ f = e := by
  rw [indegree, Set.ncard_eq_one]
  exact exists_congr fun e => Set.ext_iff

theorem outdegree_eq_one_iff (v : V) : G.outdegree v = 1 ↔ ∃ e, ∀ f, G.source f = v ↔ f = e := by
  rw [outdegree, Set.ncard_eq_one]
  exact exists_congr fun e => Set.ext_iff

/-- The indegree of a vertex is the number of arcs of a finite set holding exactly the arcs into it. -/
theorem indegree_eq_card_of_forall_iff {v : V} (S : Finset E) (hS : ∀ e, G.target e = v ↔ e ∈ S) :
    G.indegree v = S.card := by
  rw [indegree, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext hS)

/-- The outdegree of a vertex is the number of arcs of a finite set holding exactly the arcs out of
it. -/
theorem outdegree_eq_card_of_forall_iff {v : V} (S : Finset E)
    (hS : ∀ e, G.source e = v ↔ e ∈ S) : G.outdegree v = S.card := by
  rw [outdegree, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext hS)

/-- The indegree of a vertex, as a count of arcs. -/
theorem indegree_eq_card_filter [Fintype E] [DecidableEq V] (v : V) :
    G.indegree v = (Finset.univ.filter fun e => G.target e = v).card :=
  G.indegree_eq_card_of_forall_iff _ fun e => by simp

/-- The outdegree of a vertex, as a count of arcs. -/
theorem outdegree_eq_card_filter [Fintype E] [DecidableEq V] (v : V) :
    G.outdegree v = (Finset.univ.filter fun e => G.source e = v).card :=
  G.outdegree_eq_card_of_forall_iff _ fun e => by simp

end Phylogenetics.DirectedMultigraph
