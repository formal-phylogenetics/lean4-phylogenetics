module

public import Phylogenetics.Tree.GeneTree.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Timed gene trees

A *timed tree* (`Phylogenetics.TimedTree`) is a rooted binary gene tree (`Phylogenetics.GeneTree`)
whose nodes carry heights in coalescent units, as the gene trees with their coalescence times that
Kingman's coalescent and the multispecies coalescent produce. `height C` is the height of the node
with cluster `C`; its values on the sets that are not clusters are not used. The leaves need not
be at the same height.

* `TimedTree.leaf`, `TimedTree.join`: a lineage sampled at a height, and two lineages coalescing
  at a height.
* `TimedTree.mrcaHeight`, `TimedTree.parentHeight`, `TimedTree.rootHeight`: the heights of the
  most recent common ancestor of a set of taxa, of the parent of a node, and of the root.
* `TimedTree.Built`: the timed trees built from leaves by joins of trees with disjoint taxa, each
  at a height not below the roots of the two trees it joins.
* `TimedTree.lower T c`: the heights measured from `c`; `TimedTree.shape`, `TimedTree.profile`:
  the taxa and the clusters of a timed tree, and the heights of its clusters.

## Main results

* `TimedTree.Built.sum_path`: in a built tree, the total length of the edges on the path from a
  taxon to the root is the height of the root minus that of the taxon.
* `TimedTree.Built.sum_pair`: the length of the path between two taxa is twice the height of
  their most recent common ancestor minus their heights.
* `TimedTree.Built.height_mono`: in a built tree, heights grow towards the root.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

/-- A rooted binary gene tree whose nodes carry heights in coalescent units: `height C` is the
height of the node with cluster `C`, and its values on the other sets are not used. The leaves
need not be at the same height (a species tree in coalescent units need not be ultrametric). The
trees whose heights grow towards the root are those of `TimedTree.Built`. -/
structure TimedTree (X : Type*) where
  /-- The rooted binary gene tree. -/
  tree : GeneTree X
  /-- The height of the node with cluster `C`. -/
  height : Finset X → ℝ

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- A single lineage sampled at height `h`. -/
def leaf (x : X) (h : ℝ) : TimedTree X := ⟨.leaf x, fun _ => h⟩

/-- Two lineages coalescing at height `t`: a new root above the roots of `u` and `v`. -/
def join (u v : TimedTree X) (t : ℝ) : TimedTree X where
  tree := .node u.tree v.tree
  height C :=
    if C = u.tree.leafSet ∪ v.tree.leafSet then t
    else if C ∈ u.tree.clusters then u.height C else v.height C

/-- The height of the lowest node whose cluster contains `S`; for `S = {u, v}`, the height of the
most recent common ancestor of `u` and `v`. -/
def mrcaHeight (T : TimedTree X) (S : Finset X) : ℝ :=
  sInf (T.height '' {C | C ∈ T.tree.clusters ∧ S ⊆ C})

/-- The height of the parent of the node with cluster `C`: the lowest node whose cluster strictly
contains `C`. -/
def parentHeight (T : TimedTree X) (C : Finset X) : ℝ :=
  sInf (T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D})

/-- The shape of a timed tree: its set of taxa and its clusters. -/
def shape (T : TimedTree X) : Finset X × Finset (Finset X) := (T.tree.leafSet, T.tree.clusters)

/-- The clusters of `T` with the heights of their nodes: the shape of `T` (its taxa and its
clusters) and the height of each cluster (`0` on the sets that are not clusters). -/
def profile (T : TimedTree X) : (Finset X × Finset (Finset X)) × (Finset X → ℝ) :=
  (T.shape, fun C => if C ∈ T.tree.clusters then T.height C else 0)

/-- The timed tree `T` with its heights measured from the height `c`. -/
def lower (T : TimedTree X) (c : ℝ) : TimedTree X := ⟨T.tree, fun C => T.height C - c⟩

omit [DecidableEq X] in
@[simp] theorem tree_leaf (x : X) (h : ℝ) : (leaf x h).tree = .leaf x := rfl

@[simp] theorem tree_join (u v : TimedTree X) (t : ℝ) : (u.join v t).tree = .node u.tree v.tree :=
  rfl

omit [DecidableEq X] in
@[simp] theorem height_leaf (x : X) (h : ℝ) (C : Finset X) : (leaf x h).height C = h := rfl

theorem height_join (u v : TimedTree X) (t : ℝ) (C : Finset X) :
    (u.join v t).height C = if C = u.tree.leafSet ∪ v.tree.leafSet then t
      else if C ∈ u.tree.clusters then u.height C else v.height C := rfl

theorem clusters_join (u v : TimedTree X) (t : ℝ) :
    (u.join v t).tree.clusters =
      insert (u.tree.leafSet ∪ v.tree.leafSet) (u.tree.clusters ∪ v.tree.clusters) := rfl

theorem leafSet_join (u v : TimedTree X) (t : ℝ) :
    (u.join v t).tree.leafSet = u.tree.leafSet ∪ v.tree.leafSet := GeneTree.leafSet_node _ _

section Join

variable {u v : TimedTree X} (t : ℝ) (hd : Disjoint u.tree.leafSet v.tree.leafSet)
include hd

theorem union_notMem_clusters_left : u.tree.leafSet ∪ v.tree.leafSet ∉ u.tree.clusters := by
  intro h
  obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty v.tree
  have := GeneTree.subset_leafSet_of_mem_clusters h (mem_union_right _ hy)
  exact disjoint_left.1 hd this hy

theorem union_notMem_clusters_right : u.tree.leafSet ∪ v.tree.leafSet ∉ v.tree.clusters := by
  intro h
  obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty u.tree
  have := GeneTree.subset_leafSet_of_mem_clusters h (mem_union_left _ hy)
  exact disjoint_left.1 hd hy this

theorem notMem_clusters_right_of_mem_left {C : Finset X} (hC : C ∈ u.tree.clusters) :
    C ∉ v.tree.clusters := by
  intro h
  obtain ⟨y, hy⟩ := GeneTree.nonempty_of_mem_clusters hC
  exact disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hy)
    (GeneTree.subset_leafSet_of_mem_clusters h hy)

theorem height_join_of_mem_left {C : Finset X} (hC : C ∈ u.tree.clusters) :
    (u.join v t).height C = u.height C := by
  have h1 : C ≠ u.tree.leafSet ∪ v.tree.leafSet := fun h =>
    union_notMem_clusters_left hd (h ▸ hC)
  rw [height_join, ite_eq_right h1, ite_eq_left hC]

theorem height_join_of_mem_right {C : Finset X} (hC : C ∈ v.tree.clusters) :
    (u.join v t).height C = v.height C := by
  have h1 : C ≠ u.tree.leafSet ∪ v.tree.leafSet := fun h =>
    union_notMem_clusters_right hd (h ▸ hC)
  rw [height_join, ite_eq_right h1,
    ite_eq_right (fun h => notMem_clusters_right_of_mem_left hd h hC)]

omit hd in
theorem height_join_union : (u.join v t).height (u.tree.leafSet ∪ v.tree.leafSet) = t :=
  ite_eq_left rfl

end Join

/-! ### Most recent common ancestors -/

/-- The height of the most recent common ancestor of `S` is the least height of a cluster
containing `S`, and is attained. -/
theorem mrcaHeight_spec (T : TimedTree X) {S : Finset X} (hS : S ⊆ T.tree.leafSet) :
    (∃ C ∈ T.tree.clusters, S ⊆ C ∧ T.height C = T.mrcaHeight S) ∧
      ∀ C ∈ T.tree.clusters, S ⊆ C → T.mrcaHeight S ≤ T.height C := by
  set A := T.height '' {C | C ∈ T.tree.clusters ∧ S ⊆ C}
  have hfin : A.Finite := by
    refine Set.Finite.image _ (T.tree.clusters.finite_toSet.subset ?_)
    intro C hC
    exact hC.1
  have hne : A.Nonempty := ⟨_, T.tree.leafSet, ⟨T.tree.leafSet_mem_clusters, hS⟩, rfl⟩
  refine ⟨?_, fun C hC hSC => csInf_le hfin.bddBelow ⟨C, ⟨hC, hSC⟩, rfl⟩⟩
  obtain ⟨C, ⟨hC, hSC⟩, hCeq⟩ := hne.csInf_mem hfin
  exact ⟨C, hC, hSC, hCeq⟩

theorem mrcaHeight_eq_of {T : TimedTree X} {S : Finset X} {m : ℝ}
    (hm : ∃ C ∈ T.tree.clusters, S ⊆ C ∧ T.height C = m)
    (hle : ∀ C ∈ T.tree.clusters, S ⊆ C → m ≤ T.height C) : T.mrcaHeight S = m := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨C, hC, hSC, rfl⟩ := hm
    exact ⟨C, ⟨hC, hSC⟩, rfl⟩
  · rintro _ ⟨C, ⟨hC, hSC⟩, rfl⟩
    exact hle C hC hSC

/-- The most recent common ancestor of a set of taxa on the left of a join. -/
theorem mrcaHeight_join_left {u v : TimedTree X} (t : ℝ)
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) {S : Finset X} (hS : S ⊆ u.tree.leafSet)
    (hSne : S.Nonempty) : (u.join v t).mrcaHeight S = min t (u.mrcaHeight S) := by
  obtain ⟨⟨C₀, hC₀, hSC₀, hC₀eq⟩, hle⟩ := u.mrcaHeight_spec hS
  refine mrcaHeight_eq_of ?_ ?_
  · rcases le_total t (u.mrcaHeight S) with h | h
    · refine ⟨u.tree.leafSet ∪ v.tree.leafSet, mem_insert_self _ _,
        hS.trans subset_union_left, ?_⟩
      rw [height_join_union, min_eq_left h]
    · refine ⟨C₀, mem_insert_of_mem (mem_union_left _ hC₀), hSC₀, ?_⟩
      rw [height_join_of_mem_left t hd hC₀, hC₀eq, min_eq_right h]
  · intro C hC hSC
    rw [clusters_join, mem_insert, mem_union] at hC
    rcases hC with rfl | hC | hC
    · rw [height_join_union]
      exact min_le_left _ _
    · rw [height_join_of_mem_left t hd hC]
      exact (min_le_right _ _).trans (hle C hC hSC)
    · obtain ⟨y, hy⟩ := hSne
      exact absurd (GeneTree.subset_leafSet_of_mem_clusters hC (hSC hy))
        (disjoint_left.1 hd (hS hy))

/-- The most recent common ancestor of a set of taxa on the right of a join. -/
theorem mrcaHeight_join_right {u v : TimedTree X} (t : ℝ)
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) {S : Finset X} (hS : S ⊆ v.tree.leafSet)
    (hSne : S.Nonempty) : (u.join v t).mrcaHeight S = min t (v.mrcaHeight S) := by
  obtain ⟨⟨C₀, hC₀, hSC₀, hC₀eq⟩, hle⟩ := v.mrcaHeight_spec hS
  refine mrcaHeight_eq_of ?_ ?_
  · rcases le_total t (v.mrcaHeight S) with h | h
    · refine ⟨u.tree.leafSet ∪ v.tree.leafSet, mem_insert_self _ _,
        hS.trans subset_union_right, ?_⟩
      rw [height_join_union, min_eq_left h]
    · refine ⟨C₀, mem_insert_of_mem (mem_union_right _ hC₀), hSC₀, ?_⟩
      rw [height_join_of_mem_right t hd hC₀, hC₀eq, min_eq_right h]
  · intro C hC hSC
    rw [clusters_join, mem_insert, mem_union] at hC
    rcases hC with rfl | hC | hC
    · rw [height_join_union]
      exact min_le_left _ _
    · obtain ⟨y, hy⟩ := hSne
      exact absurd (hS hy)
        (disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC (hSC hy)))
    · rw [height_join_of_mem_right t hd hC]
      exact (min_le_right _ _).trans (hle C hC hSC)

/-- The most recent common ancestor of a set of taxa on both sides of a join is the join. -/
theorem mrcaHeight_join_of_not_subset {u v : TimedTree X} (t : ℝ) {S : Finset X}
    (hS : S ⊆ u.tree.leafSet ∪ v.tree.leafSet) (hu : ¬ S ⊆ u.tree.leafSet)
    (hv : ¬ S ⊆ v.tree.leafSet) : (u.join v t).mrcaHeight S = t := by
  refine mrcaHeight_eq_of ⟨_, mem_insert_self _ _, hS, height_join_union t⟩ ?_
  intro C hC hSC
  rw [clusters_join, mem_insert, mem_union] at hC
  rcases hC with rfl | hC | hC
  · rw [height_join_union]
  · exact absurd (hSC.trans (GeneTree.subset_leafSet_of_mem_clusters hC)) hu
  · exact absurd (hSC.trans (GeneTree.subset_leafSet_of_mem_clusters hC)) hv

/-! ### Parents -/

theorem parentHeight_eq_of {T : TimedTree X} {C : Finset X} {m : ℝ}
    (hm : ∃ D ∈ T.tree.clusters, C ⊂ D ∧ T.height D = m)
    (hle : ∀ D ∈ T.tree.clusters, C ⊂ D → m ≤ T.height D) : T.parentHeight C = m := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨D, hD, hCD, rfl⟩ := hm
    exact ⟨D, ⟨hD, hCD⟩, rfl⟩
  · rintro _ ⟨D, ⟨hD, hCD⟩, rfl⟩
    exact hle D hD hCD

/-- The height of the parent of a node other than the root is the least height of a cluster
strictly containing it, and is attained. -/
theorem parentHeight_spec (T : TimedTree X) {C : Finset X} (hC : C ⊂ T.tree.leafSet) :
    (∃ D ∈ T.tree.clusters, C ⊂ D ∧ T.height D = T.parentHeight C) ∧
      ∀ D ∈ T.tree.clusters, C ⊂ D → T.parentHeight C ≤ T.height D := by
  set A := T.height '' {D | D ∈ T.tree.clusters ∧ C ⊂ D}
  have hfin : A.Finite := by
    refine Set.Finite.image _ (T.tree.clusters.finite_toSet.subset ?_)
    intro D hD
    exact hD.1
  have hne : A.Nonempty := ⟨_, T.tree.leafSet, ⟨T.tree.leafSet_mem_clusters, hC⟩, rfl⟩
  refine ⟨?_, fun D hD hCD => csInf_le hfin.bddBelow ⟨D, ⟨hD, hCD⟩, rfl⟩⟩
  obtain ⟨D, ⟨hD, hCD⟩, hDeq⟩ := hne.csInf_mem hfin
  exact ⟨D, hD, hCD, hDeq⟩

/-! ### Trees whose heights grow towards the root -/

/-- The height of the root. -/
def rootHeight (T : TimedTree X) : ℝ := T.height T.tree.leafSet

@[simp] theorem rootHeight_leaf (x : X) (h : ℝ) : (leaf x h).rootHeight = h := rfl

@[simp] theorem rootHeight_join (u v : TimedTree X) (t : ℝ) : (u.join v t).rootHeight = t := by
  rw [rootHeight, leafSet_join]
  exact height_join_union t

/-- A timed tree built from leaves by joins of trees with disjoint sets of taxa, each join at a
height not below the roots of the two trees it joins. -/
inductive Built : TimedTree X → Prop
  | leaf (x : X) (h : ℝ) : Built (leaf x h)
  | join {u v : TimedTree X} {t : ℝ} : Built u → Built v →
      Disjoint u.tree.leafSet v.tree.leafSet → u.rootHeight ≤ t → v.rootHeight ≤ t →
        Built (u.join v t)

/-- The taxa of a built tree are distinct. -/
theorem Built.nodup {T : TimedTree X} (hT : T.Built) : T.tree.leaves.Nodup := by
  induction hT with
  | leaf x h => simp [GeneTree.leaves]
  | join hu hv hd _ _ ihu ihv =>
    simp only [tree_join, GeneTree.leaves]
    refine List.nodup_append.2 ⟨ihu, ihv, fun a ha b hb hab => ?_⟩
    subst hab
    exact disjoint_left.1 hd (GeneTree.mem_leafSet.2 ha) (GeneTree.mem_leafSet.2 hb)

/-- In a built tree, no node is higher than the root. -/
theorem Built.height_le_rootHeight {T : TimedTree X} (hT : T.Built) {C : Finset X}
    (hC : C ∈ T.tree.clusters) : T.height C ≤ T.rootHeight := by
  induction hT with
  | leaf x h => simp only [height_leaf, rootHeight_leaf, le_refl]
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [rootHeight_join]
    rw [clusters_join, mem_insert, mem_union] at hC
    rcases hC with rfl | hC | hC
    · rw [height_join_union]
    · rw [height_join_of_mem_left t hd hC]
      exact (ihu hC).trans hut
    · rw [height_join_of_mem_right t hd hC]
      exact (ihv hC).trans hvt

/-- In a built tree, the most recent common ancestor of a set of taxa is not higher than the
root. -/
theorem mrcaHeight_le_rootHeight {T : TimedTree X} {S : Finset X} (hS : S ⊆ T.tree.leafSet) :
    T.mrcaHeight S ≤ T.rootHeight :=
  (T.mrcaHeight_spec hS).2 _ T.tree.leafSet_mem_clusters hS

section BuiltJoin

variable {u v : TimedTree X} {t : ℝ} (hu : u.Built) (hv : v.Built)
  (hd : Disjoint u.tree.leafSet v.tree.leafSet) (hut : u.rootHeight ≤ t) (hvt : v.rootHeight ≤ t)

include hd hut in
/-- The parent of a node of the left tree of a join, other than its root. -/
theorem parentHeight_join_of_mem_left {C : Finset X} (hC : C ∈ u.tree.clusters)
    (hCU : C ≠ u.tree.leafSet) : (u.join v t).parentHeight C = u.parentHeight C := by
  have hCs : C ⊂ u.tree.leafSet :=
    ssubset_of_subset_of_ne (GeneTree.subset_leafSet_of_mem_clusters hC) hCU
  obtain ⟨⟨D₀, hD₀, hCD₀, hD₀eq⟩, hle⟩ := u.parentHeight_spec hCs
  refine parentHeight_eq_of ⟨D₀, mem_insert_of_mem (mem_union_left _ hD₀), hCD₀, ?_⟩ ?_
  · rw [height_join_of_mem_left t hd hD₀, hD₀eq]
  · intro D hD hCD
    rw [clusters_join, mem_insert, mem_union] at hD
    rcases hD with rfl | hD | hD
    · rw [height_join_union]
      exact (hle _ u.tree.leafSet_mem_clusters hCs).trans hut
    · rw [height_join_of_mem_left t hd hD]
      exact hle D hD hCD
    · obtain ⟨y, hy⟩ := GeneTree.nonempty_of_mem_clusters hC
      exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD.subset hy))
        (disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hy))

include hd hvt in
/-- The parent of a node of the right tree of a join, other than its root. -/
theorem parentHeight_join_of_mem_right {C : Finset X} (hC : C ∈ v.tree.clusters)
    (hCV : C ≠ v.tree.leafSet) : (u.join v t).parentHeight C = v.parentHeight C := by
  have hCs : C ⊂ v.tree.leafSet :=
    ssubset_of_subset_of_ne (GeneTree.subset_leafSet_of_mem_clusters hC) hCV
  obtain ⟨⟨D₀, hD₀, hCD₀, hD₀eq⟩, hle⟩ := v.parentHeight_spec hCs
  refine parentHeight_eq_of ⟨D₀, mem_insert_of_mem (mem_union_right _ hD₀), hCD₀, ?_⟩ ?_
  · rw [height_join_of_mem_right t hd hD₀, hD₀eq]
  · intro D hD hCD
    rw [clusters_join, mem_insert, mem_union] at hD
    rcases hD with rfl | hD | hD
    · rw [height_join_union]
      exact (hle _ v.tree.leafSet_mem_clusters hCs).trans hvt
    · obtain ⟨y, hy⟩ := GeneTree.nonempty_of_mem_clusters hC
      exact absurd (GeneTree.subset_leafSet_of_mem_clusters hC hy)
        (disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD.subset hy)))
    · rw [height_join_of_mem_right t hd hD]
      exact hle D hD hCD

include hd in
/-- The parent of the root of the left tree of a join is the join. -/
theorem parentHeight_join_leafSet_left : (u.join v t).parentHeight u.tree.leafSet = t := by
  obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty v.tree
  have hss : u.tree.leafSet ⊂ u.tree.leafSet ∪ v.tree.leafSet :=
    Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h =>
      disjoint_left.1 hd (h.symm ▸ mem_union_right _ hy : y ∈ u.tree.leafSet) hy⟩
  refine parentHeight_eq_of ⟨_, mem_insert_self _ _, hss, height_join_union t⟩ ?_
  intro D hD hCD
  rw [clusters_join, mem_insert, mem_union] at hD
  rcases hD with rfl | hD | hD
  · rw [height_join_union]
  · exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD) (not_subset_of_ssubset hCD)
  · obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty u.tree
    exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD.subset hx))
      (disjoint_left.1 hd hx)

include hd in
/-- The parent of the root of the right tree of a join is the join. -/
theorem parentHeight_join_leafSet_right : (u.join v t).parentHeight v.tree.leafSet = t := by
  obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty u.tree
  have hss : v.tree.leafSet ⊂ u.tree.leafSet ∪ v.tree.leafSet :=
    Finset.ssubset_iff_subset_ne.2 ⟨subset_union_right, fun h =>
      disjoint_left.1 hd hy (h.symm ▸ mem_union_left _ hy : y ∈ v.tree.leafSet)⟩
  refine parentHeight_eq_of ⟨_, mem_insert_self _ _, hss, height_join_union t⟩ ?_
  intro D hD hCD
  rw [clusters_join, mem_insert, mem_union] at hD
  rcases hD with rfl | hD | hD
  · rw [height_join_union]
  · obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty v.tree
    exact absurd (hx) (disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hD
      (hCD.subset hx)))
  · exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD) (not_subset_of_ssubset hCD)

end BuiltJoin

/-! ### Lengths of paths -/

theorem erase_clusters_join {u v : TimedTree X} (t : ℝ)
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) :
    (u.join v t).tree.clusters.erase (u.join v t).tree.leafSet =
      u.tree.clusters ∪ v.tree.clusters := by
  rw [clusters_join, leafSet_join, erase_insert]
  rw [mem_union, not_or]
  exact ⟨union_notMem_clusters_left hd, union_notMem_clusters_right hd⟩

theorem filter_clusters_eq_insert {T : TimedTree X} (p : Finset X → Prop) [DecidablePred p]
    (hp : p T.tree.leafSet) :
    T.tree.clusters.filter p =
      insert T.tree.leafSet ((T.tree.clusters.erase T.tree.leafSet).filter p) := by
  conv_lhs => rw [← insert_erase T.tree.leafSet_mem_clusters]
  rw [filter_insert, ite_eq_left hp]

/-- In a built tree, the total length of the edges on the path from a taxon to the root is the
height of the root minus the height of the taxon. -/
theorem Built.sum_path {T : TimedTree X} (hT : T.Built) {x : X} (hx : x ∈ T.tree.leafSet) :
    ∑ C ∈ (T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C),
      (T.parentHeight C - T.height C) = T.rootHeight - T.height {x} := by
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
        ← sub_add_sub_cancel t u.rootHeight (u.height {x}), ← ihu hx]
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
          (GeneTree.singleton_mem_clusters hx), ← sub_add_sub_cancel t v.rootHeight (v.height {x}),
          ← ihv hx]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      rw [parentHeight_join_of_mem_right hd hvt hC.1.2 hC.1.1,
        height_join_of_mem_right t hd hC.1.2]

theorem card_inter_pair_eq_one_iff_left {C : Finset X} {x y : X} (hy : y ∉ C) :
    (C ∩ {x, y}).card = 1 ↔ x ∈ C := by
  by_cases hx : x ∈ C
  · have : C ∩ {x, y} = {x} := by
      ext z
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl⟩
        · rfl
        · exact absurd hz hy
      · rintro rfl
        exact ⟨hx, Or.inl rfl⟩
    simp [this, hx]
  · have : C ∩ {x, y} = ∅ := by
      ext z
      simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hz (rfl | rfl)
      · exact hx hz
      · exact hy hz
    simp [this, hx]

theorem card_inter_pair_eq_one_iff_right {C : Finset X} {x y : X} (hx : x ∉ C) :
    (C ∩ {x, y}).card = 1 ↔ y ∈ C := by
  rw [pair_comm]
  exact card_inter_pair_eq_one_iff_left hx

/-- In a built tree, the length of the path between two taxa is twice the height of their most
recent common ancestor minus their heights. -/
theorem Built.sum_pair {T : TimedTree X} (hT : T.Built) {x y : X} (hxy : x ≠ y)
    (hx : x ∈ T.tree.leafSet) (hy : y ∈ T.tree.leafSet) :
    ∑ C ∈ (T.tree.clusters.erase T.tree.leafSet).filter (fun C => (C ∩ {x, y}).card = 1),
      (T.parentHeight C - T.height C) =
      2 * T.mrcaHeight {x, y} - T.height {x} - T.height {y} := by
  induction hT with
  | leaf z h =>
    simp only [tree_leaf, GeneTree.leafSet_leaf, mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | @join u v t hu hv hd hut hvt ihu ihv =>
    have hdc : Disjoint u.tree.clusters v.tree.clusters :=
      disjoint_left.2 fun C hC hC' => notMem_clusters_right_of_mem_left hd hC hC'
    rw [erase_clusters_join t hd, filter_union, sum_union (disjoint_filter_filter hdc)]
    rw [leafSet_join, mem_union] at hx hy
    -- the sum over the clusters of one side on which the condition is that of one taxon
    have hleft : ∀ z ∈ u.tree.leafSet, ∀ w ∉ u.tree.leafSet,
        ∑ C ∈ u.tree.clusters.filter (fun C => (C ∩ {z, w}).card = 1),
          ((u.join v t).parentHeight C - (u.join v t).height C) = t - u.height {z} := by
      intro z hz w hw
      rw [filter_congr (q := fun C => z ∈ C) (fun C hC => card_inter_pair_eq_one_iff_left
        (fun h => hw (GeneTree.subset_leafSet_of_mem_clusters hC h))),
        filter_clusters_eq_insert _ hz, sum_insert (by simp), parentHeight_join_leafSet_left hd,
        height_join_of_mem_left t hd u.tree.leafSet_mem_clusters,
        ← sub_add_sub_cancel t u.rootHeight (u.height {z}), ← hu.sum_path hz]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      rw [parentHeight_join_of_mem_left hd hut hC.1.2 hC.1.1, height_join_of_mem_left t hd hC.1.2]
    have hright : ∀ z ∈ v.tree.leafSet, ∀ w ∉ v.tree.leafSet,
        ∑ C ∈ v.tree.clusters.filter (fun C => (C ∩ {w, z}).card = 1),
          ((u.join v t).parentHeight C - (u.join v t).height C) = t - v.height {z} := by
      intro z hz w hw
      rw [filter_congr (q := fun C => z ∈ C) (fun C hC => card_inter_pair_eq_one_iff_right
        (fun h => hw (GeneTree.subset_leafSet_of_mem_clusters hC h))),
        filter_clusters_eq_insert _ hz, sum_insert (by simp), parentHeight_join_leafSet_right hd,
        height_join_of_mem_right t hd v.tree.leafSet_mem_clusters,
        ← sub_add_sub_cancel t v.rootHeight (v.height {z}), ← hv.sum_path hz]
      congr 1
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      rw [parentHeight_join_of_mem_right hd hvt hC.1.2 hC.1.1, height_join_of_mem_right t hd hC.1.2]
    -- the sum over the clusters of the side that holds neither taxon
    have hnone : ∀ (w : TimedTree X), (∀ C ∈ w.tree.clusters, x ∉ C ∧ y ∉ C) →
        ∑ C ∈ w.tree.clusters.filter (fun C => (C ∩ {x, y}).card = 1),
          ((u.join v t).parentHeight C - (u.join v t).height C) = 0 := by
      intro w hw
      refine sum_eq_zero fun C hC => ?_
      rw [mem_filter] at hC
      have : C ∩ {x, y} = ∅ := by
        ext z
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hz (rfl | rfl)
        · exact (hw C hC.1).1 hz
        · exact (hw C hC.1).2 hz
      simp [this] at hC
    -- the sum over the clusters of the side that holds both taxa
    have hboth : ∀ (w : TimedTree X), w.Built → w.rootHeight ≤ t → x ∈ w.tree.leafSet →
        y ∈ w.tree.leafSet → (∀ C ∈ w.tree.clusters, C ≠ w.tree.leafSet →
          (u.join v t).parentHeight C - (u.join v t).height C = w.parentHeight C - w.height C) →
        ∑ C ∈ w.tree.clusters.filter (fun C => (C ∩ {x, y}).card = 1),
          ((u.join v t).parentHeight C - (u.join v t).height C) =
          ∑ C ∈ (w.tree.clusters.erase w.tree.leafSet).filter (fun C => (C ∩ {x, y}).card = 1),
            (w.parentHeight C - w.height C) := by
      intro w _ _ hxw hyw hlen
      have hL : ¬ (w.tree.leafSet ∩ {x, y}).card = 1 := by
        have : w.tree.leafSet ∩ {x, y} = {x, y} := inter_eq_right.2 (by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hxw
          · exact hyw)
        rw [this, card_pair hxy]
        decide
      conv_lhs => rw [← insert_erase w.tree.leafSet_mem_clusters]
      rw [filter_insert, ite_eq_right hL]
      refine sum_congr rfl fun C hC => ?_
      rw [mem_filter, mem_erase] at hC
      exact hlen C hC.1.2 hC.1.1
    have hpair : ∀ (A : Finset X), x ∈ A → y ∈ A → ({x, y} : Finset X) ⊆ A := by
      intro A hxA hyA z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxA
      · exact hyA
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hboth u hu hut hx hy (fun C hC hCU => by
          rw [parentHeight_join_of_mem_left hd hut hC hCU, height_join_of_mem_left t hd hC]),
        hnone v (fun C hC => ⟨fun h => disjoint_left.1 hd hx
          (GeneTree.subset_leafSet_of_mem_clusters hC h), fun h => disjoint_left.1 hd hy
          (GeneTree.subset_leafSet_of_mem_clusters hC h)⟩), add_zero, ihu hx hy,
        mrcaHeight_join_left t hd (hpair _ hx hy) (insert_nonempty _ _),
        min_eq_right ((mrcaHeight_le_rootHeight (hpair _ hx hy)).trans hut),
        height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hx),
        height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hy)]
    · have hyu : y ∉ u.tree.leafSet := fun h => disjoint_left.1 hd h hy
      have hxv : x ∉ v.tree.leafSet := fun h => disjoint_left.1 hd hx h
      rw [hleft x hx y hyu, hright y hy x hxv,
        mrcaHeight_join_of_not_subset t (hpair _ (mem_union_left _ hx) (mem_union_right _ hy))
          (fun h => hyu (h (by simp))) (fun h => hxv (h (by simp))),
        height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hx),
        height_join_of_mem_right t hd (GeneTree.singleton_mem_clusters hy)]
      ring
    · have hxu : x ∉ u.tree.leafSet := fun h => disjoint_left.1 hd h hx
      have hyv : y ∉ v.tree.leafSet := fun h => disjoint_left.1 hd hy h
      have e : ({x, y} : Finset X) = {y, x} := pair_comm x y
      rw [e, hleft y hy x hxu, hright x hx y hyv,
        mrcaHeight_join_of_not_subset t (e ▸ hpair _ (mem_union_right _ hx) (mem_union_left _ hy))
          (fun h => hxu (h (by simp))) (fun h => hyv (h (by simp))),
        height_join_of_mem_right t hd (GeneTree.singleton_mem_clusters hx),
        height_join_of_mem_left t hd (GeneTree.singleton_mem_clusters hy)]
      ring
    · rw [hboth v hv hvt hx hy (fun C hC hCV => by
          rw [parentHeight_join_of_mem_right hd hvt hC hCV, height_join_of_mem_right t hd hC]),
        hnone u (fun C hC => ⟨fun h => disjoint_left.1 hd
          (GeneTree.subset_leafSet_of_mem_clusters hC h) hx, fun h => disjoint_left.1 hd
          (GeneTree.subset_leafSet_of_mem_clusters hC h) hy⟩), zero_add, ihv hx hy,
        mrcaHeight_join_right t hd (hpair _ hx hy) (insert_nonempty _ _),
        min_eq_right ((mrcaHeight_le_rootHeight (hpair _ hx hy)).trans hvt),
        height_join_of_mem_right t hd (GeneTree.singleton_mem_clusters hx),
        height_join_of_mem_right t hd (GeneTree.singleton_mem_clusters hy)]

/-- In a built tree, a cluster is not higher than a cluster containing it. -/
theorem Built.height_mono {T : TimedTree X} (hT : T.Built) {C D : Finset X}
    (hC : C ∈ T.tree.clusters) (hD : D ∈ T.tree.clusters) (hCD : C ⊆ D) :
    T.height C ≤ T.height D := by
  induction hT with
  | leaf x h => simp
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [clusters_join, mem_insert, mem_union] at hC hD
    rcases hD with rfl | hD | hD
    · rw [height_join_union]
      rcases hC with rfl | hC | hC
      · rw [height_join_union]
      · rw [height_join_of_mem_left t hd hC]
        exact (hu.height_le_rootHeight hC).trans hut
      · rw [height_join_of_mem_right t hd hC]
        exact (hv.height_le_rootHeight hC).trans hvt
    · rcases hC with rfl | hC | hC
      · obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty v.tree
        exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD (mem_union_right _ hy)))
          (disjoint_right.1 hd hy)
      · rw [height_join_of_mem_left t hd hC, height_join_of_mem_left t hd hD]
        exact ihu hC hD
      · obtain ⟨y, hy⟩ := GeneTree.nonempty_of_mem_clusters hC
        exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD hy))
          (disjoint_right.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hy))
    · rcases hC with rfl | hC | hC
      · obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty u.tree
        exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD (mem_union_left _ hy)))
          (disjoint_left.1 hd hy)
      · obtain ⟨y, hy⟩ := GeneTree.nonempty_of_mem_clusters hC
        exact absurd (GeneTree.subset_leafSet_of_mem_clusters hD (hCD hy))
          (disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hy))
      · rw [height_join_of_mem_right t hd hC, height_join_of_mem_right t hd hD]
        exact ihv hC hD

/-- The shape of a join. -/
theorem shape_join (u v : TimedTree X) (t : ℝ) :
    (u.join v t).shape = (u.shape.1 ∪ v.shape.1, insert (u.shape.1 ∪ v.shape.1)
      (u.shape.2 ∪ v.shape.2)) := by
  simp [shape, join, GeneTree.leafSet_node, GeneTree.clusters]

/-! ### Lowering the heights -/

omit [DecidableEq X] in
@[simp] theorem tree_lower (T : TimedTree X) (c : ℝ) : (T.lower c).tree = T.tree := rfl

omit [DecidableEq X] in
@[simp] theorem height_lower (T : TimedTree X) (c : ℝ) (C : Finset X) :
    (T.lower c).height C = T.height C - c := rfl

omit [DecidableEq X] in
theorem lower_leaf (x : X) (h c : ℝ) : (leaf x h).lower c = leaf x (h - c) := rfl

theorem lower_join (u v : TimedTree X) (t c : ℝ) :
    (u.join v t).lower c = (u.lower c).join (v.lower c) (t - c) := by
  simp only [lower, join]
  congr 1
  funext C
  split_ifs <;> simp_all

theorem rootHeight_lower (T : TimedTree X) (c : ℝ) : (T.lower c).rootHeight = T.rootHeight - c :=
  rfl

/-- Lowering the heights of a built tree gives a built tree. -/
theorem Built.lower {T : TimedTree X} (hT : T.Built) (c : ℝ) : (T.lower c).Built := by
  induction hT with
  | leaf x h => rw [lower_leaf]; exact .leaf x _
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [lower_join]
    exact .join ihu ihv hd (by rw [rootHeight_lower]; linarith) (by rw [rootHeight_lower]; linarith)

/-- The most recent common ancestors of a tree with lowered heights. -/
theorem mrcaHeight_lower (T : TimedTree X) (c : ℝ) {S : Finset X} (hS : S ⊆ T.tree.leafSet) :
    (T.lower c).mrcaHeight S = T.mrcaHeight S - c := by
  obtain ⟨⟨C₀, hC₀, hSC₀, hC₀eq⟩, hle⟩ := T.mrcaHeight_spec hS
  refine mrcaHeight_eq_of ⟨C₀, hC₀, hSC₀, by rw [height_lower, hC₀eq]⟩ fun C hC hSC => ?_
  rw [height_lower]
  linarith [hle C hC hSC]

end TimedTree

end Phylogenetics
