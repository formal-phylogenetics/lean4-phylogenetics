module

public import Phylogenetics.Tree.GeneTree.Timed

/-!
# Telescoping sums along the paths of a built timed tree

For a timed tree built by joins (`TimedTree.Built`) and any function `F` of the height, the sum of
`F (parentHeight C) - F (height C)` over the edges on the path from a taxon `x` up to the root, or
up to the most recent common ancestor of `x` and another taxon `y`, telescopes. With `F` the
identity these are the path lengths of `TimedTree.Built.sum_path`; with `F` an antiderivative of a
rate, they are lengths in substitution units under a rate that varies with time.

## Main results

* `TimedTree.Built.sum_path_fun`: from `x` to the root.
* `TimedTree.Built.sum_side_fun`: from `x` to the most recent common ancestor of `x` and `y`.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- In a built tree, the increments of `F` along the path from a taxon to the root add up to the
increment of `F` from the taxon to the root. -/
theorem Built.sum_path_fun {T : TimedTree X} (hT : T.Built) (F : ℝ → ℝ) {x : X}
    (hx : x ∈ T.tree.leafSet) :
    ∑ C ∈ (T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C),
      (F (T.parentHeight C) - F (T.height C)) = F T.rootHeight - F (T.height {x}) := by
  induction hT with
  | leaf y h => simp [GeneTree.clusters, GeneTree.leafSet_leaf]
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [erase_clusters_join t hd, filter_union, sum_union (disjoint_filter_filter
      (disjoint_left.2 fun C hC hC' => notMem_clusters_right_of_mem_left hd hC hC'))]
    rw [leafSet_join, mem_union] at hx
    rcases hx with hx | hx
    · have h0 : v.tree.clusters.filter (fun C => x ∈ C) = ∅ := by
        refine filter_eq_empty_iff.2 fun C hC hxC => ?_
        exact disjoint_left.1 hd hx (GeneTree.subset_leafSet_of_mem_clusters hC hxC)
      rw [h0, sum_empty, add_zero, filter_clusters_eq_insert _ hx, sum_insert (by simp),
        parentHeight_join_leafSet_left hd, height_join_of_mem_left t hd u.tree.leafSet_mem_clusters,
        rootHeight_join, height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hx),
        ← sub_add_sub_cancel (F t) (F u.rootHeight) (F (u.height {x})), ← ihu hx]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      rw [parentHeight_join_of_mem_left hd hut hC.1.2 hC.1.1,
        height_join_of_mem_left t hd hC.1.2]
    · have h0 : u.tree.clusters.filter (fun C => x ∈ C) = ∅ := by
        refine filter_eq_empty_iff.2 fun C hC hxC => ?_
        exact disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hxC) hx
      rw [h0, sum_empty, zero_add, filter_clusters_eq_insert _ hx, sum_insert (by simp),
        parentHeight_join_leafSet_right hd, height_join_of_mem_right t hd
          v.tree.leafSet_mem_clusters, rootHeight_join, height_join_of_mem_right t hd
          (GeneTree.singleton_mem_clusters hx),
          ← sub_add_sub_cancel (F t) (F v.rootHeight) (F (v.height {x})),
        ← ihv hx]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      rw [parentHeight_join_of_mem_right hd hvt hC.1.2 hC.1.1,
        height_join_of_mem_right t hd hC.1.2]

/-- In a built tree, the increments of `F` along the path from a taxon `x` up to the most recent
common ancestor of `x` and another taxon `y` add up to the increment of `F` between them. -/
theorem Built.sum_side_fun {T : TimedTree X} (hT : T.Built) (F : ℝ → ℝ) {x y : X} (hxy : x ≠ y)
    (hx : x ∈ T.tree.leafSet) (hy : y ∈ T.tree.leafSet) :
    ∑ C ∈ (T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C ∧ y ∉ C),
      (F (T.parentHeight C) - F (T.height C)) = F (T.mrcaHeight {x, y}) - F (T.height {x}) := by
  induction hT with
  | leaf z h =>
    simp only [tree_leaf, GeneTree.leafSet_leaf, mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | @join u v t hu hv hd hut hvt ihu ihv =>
    have hdc : Disjoint u.tree.clusters v.tree.clusters :=
      disjoint_left.2 fun C hC hC' => notMem_clusters_right_of_mem_left hd hC hC'
    have hpair : ∀ (A : Finset X), x ∈ A → y ∈ A → ({x, y} : Finset X) ⊆ A := by
      intro A hxA hyA z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxA
      · exact hyA
    rw [erase_clusters_join t hd, filter_union, sum_union (disjoint_filter_filter hdc)]
    rw [leafSet_join, mem_union] at hx hy
    rcases hx with hx | hx
    · have h0 : v.tree.clusters.filter (fun C => x ∈ C ∧ y ∉ C) = ∅ := by
        refine filter_eq_empty_iff.2 fun C hC hxC => ?_
        exact disjoint_left.1 hd hx (GeneTree.subset_leafSet_of_mem_clusters hC hxC.1)
      rw [h0, sum_empty, add_zero,
        height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hx)]
      rcases hy with hy | hy
      · -- both taxa on the left
        have hL : ¬ (x ∈ u.tree.leafSet ∧ y ∉ u.tree.leafSet) := fun h => h.2 hy
        conv_lhs => rw [← insert_erase u.tree.leafSet_mem_clusters]
        rw [filter_insert, ite_eq_right hL,
          mrcaHeight_join_left t hd (hpair _ hx hy) (insert_nonempty _ _),
          min_eq_right ((mrcaHeight_le_rootHeight (hpair _ hx hy)).trans hut), ← ihu hx hy]
        refine sum_congr rfl fun C hC => ?_
        rw [mem_filter, mem_erase] at hC
        rw [parentHeight_join_of_mem_left hd hut hC.1.2 hC.1.1,
          height_join_of_mem_left t hd hC.1.2]
      · -- the taxa on both sides
        have hyu : y ∉ u.tree.leafSet := fun h => disjoint_left.1 hd h hy
        have hxv : x ∉ v.tree.leafSet := fun h => disjoint_left.1 hd hx h
        rw [filter_congr (p := fun C => x ∈ C ∧ y ∉ C) (q := fun C => x ∈ C) (fun C hC =>
            and_iff_left (fun h => hyu (GeneTree.subset_leafSet_of_mem_clusters hC h))),
          filter_clusters_eq_insert _ hx, sum_insert (by simp), parentHeight_join_leafSet_left hd,
          height_join_of_mem_left t hd u.tree.leafSet_mem_clusters,
          mrcaHeight_join_of_not_subset t (hpair _ (mem_union_left _ hx) (mem_union_right _ hy))
            (fun h => hyu (h (by simp))) (fun h => hxv (h (by simp))),
          ← sub_add_sub_cancel (F t) (F u.rootHeight) (F (u.height {x})), ← hu.sum_path_fun F hx]
        congr 1
        refine sum_congr rfl fun C hC => ?_
        rw [mem_filter, mem_erase] at hC
        rw [parentHeight_join_of_mem_left hd hut hC.1.2 hC.1.1,
          height_join_of_mem_left t hd hC.1.2]
    · have h0 : u.tree.clusters.filter (fun C => x ∈ C ∧ y ∉ C) = ∅ := by
        refine filter_eq_empty_iff.2 fun C hC hxC => ?_
        exact disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hxC.1) hx
      rw [h0, sum_empty, zero_add,
        height_join_of_mem_right t hd (GeneTree.singleton_mem_clusters hx)]
      rcases hy with hy | hy
      · -- the taxa on both sides
        have hyv : y ∉ v.tree.leafSet := fun h => disjoint_left.1 hd hy h
        have hxu : x ∉ u.tree.leafSet := fun h => disjoint_left.1 hd h hx
        rw [filter_congr (p := fun C => x ∈ C ∧ y ∉ C) (q := fun C => x ∈ C) (fun C hC =>
            and_iff_left (fun h => hyv (GeneTree.subset_leafSet_of_mem_clusters hC h))),
          filter_clusters_eq_insert _ hx, sum_insert (by simp), parentHeight_join_leafSet_right hd,
          height_join_of_mem_right t hd v.tree.leafSet_mem_clusters,
          mrcaHeight_join_of_not_subset t (hpair _ (mem_union_right _ hx) (mem_union_left _ hy))
            (fun h => hxu (h (by simp))) (fun h => hyv (h (by simp))),
          ← sub_add_sub_cancel (F t) (F v.rootHeight) (F (v.height {x})), ← hv.sum_path_fun F hx]
        congr 1
        refine sum_congr rfl fun C hC => ?_
        rw [mem_filter, mem_erase] at hC
        rw [parentHeight_join_of_mem_right hd hvt hC.1.2 hC.1.1,
          height_join_of_mem_right t hd hC.1.2]
      · -- both taxa on the right
        have hL : ¬ (x ∈ v.tree.leafSet ∧ y ∉ v.tree.leafSet) := fun h => h.2 hy
        conv_lhs => rw [← insert_erase v.tree.leafSet_mem_clusters]
        rw [filter_insert, ite_eq_right hL,
          mrcaHeight_join_right t hd (hpair _ hx hy) (insert_nonempty _ _),
          min_eq_right ((mrcaHeight_le_rootHeight (hpair _ hx hy)).trans hvt), ← ihv hx hy]
        refine sum_congr rfl fun C hC => ?_
        rw [mem_filter, mem_erase] at hC
        rw [parentHeight_join_of_mem_right hd hvt hC.1.2 hC.1.1,
          height_join_of_mem_right t hd hC.1.2]

end TimedTree

end Phylogenetics
