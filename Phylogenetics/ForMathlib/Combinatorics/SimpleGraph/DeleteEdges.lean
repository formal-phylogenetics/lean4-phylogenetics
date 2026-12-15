module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Reachability after deleting edges

## Main results

* `SimpleGraph.Connected.reachable_or_reachable_deleteEdges`: without the edge `ab`, every vertex of
  a connected graph is joined to `a` or to `b`: a walk to it from `a` either avoids the edge or passes
  through `b` after its last use.
* `SimpleGraph.Connected.exists_adj_reachable_deleteEdges`: from a vertex `u`, every other vertex is
  reached through some neighbour `v` of `u` without the edge `uv`, the first edge of a path.
* `SimpleGraph.reachable_deleteEdges_iso`, `SimpleGraph.reachable_deleteEdges_singleton_iso`:
  reachability without a set of edges, or without one edge, moves along an isomorphism.

## Sources

From the repositories of the collection, <https://github.com/formal-phylogenetics>:
lean4-nanuq (`Nanuq/Basic/Combinatorics/SimpleGraph/DeleteEdges.lean`;
`Nanuq/SplitsGraphs/Theorem34/ContractedSides.lean`, `T34.exists_adj_reachable`;
`Nanuq/SplitsGraphs/Contraction/Refines.lean`, `SGC.reachable_deleteEdges_iso`) and
lean4-phylogenetics (`Phylogenetics/Tree/XTree.lean`, `SplitsEquivalence.reachable_deleteEdges_or`,
`SplitsEquivalence.exists_adj_reachable_deleteEdges`, `SplitsEquivalence.reachable_deleteEdges_iso`).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-- Without the edge `ab`, every vertex of a connected graph is joined to `a` or to `b`. -/
theorem Connected.reachable_or_reachable_deleteEdges (hG : G.Connected) (a b w : V) :
    (G.deleteEdges {s(a, b)}).Reachable a w ∨ (G.deleteEdges {s(a, b)}).Reachable b w := by
  obtain ⟨q⟩ := hG.preconnected a w
  suffices ∀ x (p : G.Walk x w), ((G.deleteEdges {s(a, b)}).Reachable a x ∨
      (G.deleteEdges {s(a, b)}).Reachable b x) →
      (G.deleteEdges {s(a, b)}).Reachable a w ∨ (G.deleteEdges {s(a, b)}).Reachable b w from
    this a q (Or.inl .rfl)
  intro x p
  clear q
  induction p with
  | nil => exact id
  | @cons x y z hxy p ih =>
    intro hx
    apply ih
    by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hadj : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.2 ⟨hxy, he⟩
      exact hx.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)

/-- From a vertex `u` of a connected graph, every other vertex `w` is reached from a neighbour `v`
of `u` without the edge `uv`. -/
theorem Connected.exists_adj_reachable_deleteEdges (hG : G.Connected) {u w : V} (hne : u ≠ w) :
    ∃ v, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable v w := by
  classical
  obtain ⟨p⟩ := hG.preconnected u w
  have hp := p.bypass_isPath
  cases h : p.bypass with
  | nil => exact absurd rfl hne
  | @cons _ v _ huv q =>
    rw [h] at hp
    have hnot : s(u, v) ∉ q.edges := fun hm =>
      ((Walk.cons_isPath_iff huv q).1 hp).2 (q.fst_mem_support_of_mem_edges hm)
    exact ⟨v, huv, ⟨q.toDeleteEdges _ fun e he hm => hnot (Set.mem_singleton_iff.1 hm ▸ he)⟩⟩

/-- Reachability without a set `A` of edges moves along an isomorphism. -/
theorem reachable_deleteEdges_iso {G' : SimpleGraph W} (φ : G ≃g G') (A : Set (Sym2 V))
    {u v : V} :
    (G'.deleteEdges {e | Sym2.map φ.symm e ∈ A}).Reachable (φ u) (φ v) ↔
      (G.deleteEdges A).Reachable u v := by
  constructor
  · intro h
    let f : G'.deleteEdges {e | Sym2.map φ.symm e ∈ A} →g G.deleteEdges A :=
      ⟨φ.symm, fun {a b} hab => by
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨φ.symm.map_adj_iff.2 hab.1, hab.2⟩⟩
    have := h.map f
    simpa [f] using this
  · intro h
    let f : G.deleteEdges A →g G'.deleteEdges {e | Sym2.map φ.symm e ∈ A} :=
      ⟨φ, fun {a b} hab => by
        rw [deleteEdges_adj] at hab ⊢
        refine ⟨φ.map_adj_iff.2 hab.1, ?_⟩
        simpa using hab.2⟩
    exact h.map f

/-- Reachability without one edge `e` moves along an isomorphism, to reachability without the
image of `e`. -/
theorem reachable_deleteEdges_singleton_iso {G' : SimpleGraph W} (φ : G ≃g G') (e : Sym2 V)
    (u v : V) :
    (G'.deleteEdges {e.map φ}).Reachable (φ u) (φ v) ↔ (G.deleteEdges {e}).Reachable u v := by
  have hset : {e' | Sym2.map φ.symm e' ∈ ({e} : Set (Sym2 V))} = {e.map φ} := by
    ext e'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      rw [Sym2.map_map]
      simp
    · rintro rfl
      rw [Sym2.map_map]
      simp
  rw [← hset]
  exact reachable_deleteEdges_iso φ {e}

end SimpleGraph
