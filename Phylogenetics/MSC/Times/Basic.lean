module

public import Phylogenetics.MSC.Times.Defs
public import Phylogenetics.Coalescent.Times.Measurable

/-!
# The multispecies coalescent with coalescence times: validity, taxa and measurability

Properties of the lineages `mscLineages σ ω A` leaving the population of a cluster `A` of a species
tree `σ` on `X`, and of the gene tree `mscGeneTree σ ω` (Rannala and Yang 2003).

[B. Rannala, Z. Yang, *Bayes estimation of species divergence times and ancestral population sizes
using DNA sequences from multiple loci*, Genetics 164 (2003) 1645–1656]

* `enteringLineages σ ω A`: the lineages entering the population of `A`, the lineage of its taxon
  if `A` is a singleton and the lineages leaving its children otherwise.
* `FitsBelow σ A T`: the taxa of `T` are in `A`, and each node of `T` is no lower than the most
  recent common ancestor in `σ` of the taxa below it.

## Main results

* `mscGeneTree_spec`: when the waiting times are nonnegative (almost surely,
  `ae_mscWait_nonneg`), the gene tree is built by joins at heights growing towards the root
  (`TimedTree.Built`), its taxa are all the taxa, and each of its nodes is no lower than the most
  recent common ancestor in `σ` of the taxa below it: two lineages coalesce only in a population
  that holds both.
* `mscLineages_eq_popRun`: the population of `A` runs `popRun` on the lineages entering it, read
  from its own sources `popSources ω A`; `lineageTaxa_mscLineages_perm`: its lineages carry each
  taxon of `A` exactly once.
* `mscLineages_congr`: the lineages leaving the population of `A` depend only on the sources of the
  populations of the clusters contained in `A`.
* `goodForest_mscLineages`: they are a good random forest (`GoodForest`), a measurable function of
  the sources.
* `speciesHeight_add_length`: the population of a child of `A` ends where that of `A` starts.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Phylogenetics

open TimedTree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Heights in the species tree -/

/-- The height of a set of taxa is that of the smallest cluster containing it. -/
theorem speciesHeight_eq_of_forall_subset (σ : SpeciesTree X) {S A : Finset X}
    (hSA : S ⊆ A) (hmin : ∀ C ∈ σ.clusters, S ⊆ C → A ⊆ C) :
    speciesHeight σ S = speciesHeight σ A := by
  unfold speciesHeight
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hC, hSC, hCu⟩
    exact ⟨hC, hmin C hC hSC, hCu⟩
  · rintro ⟨hC, hAC, hCu⟩
    exact ⟨hC, hSA.trans hAC, hCu⟩

/-- The population of a child of `A` ends where that of `A` starts. -/
theorem speciesHeight_add_length (σ : SpeciesTree X) {A B : Finset X} (hA : A ∈ σ.clusters)
    (hB : B ∈ childClusters σ.clusters A) :
    speciesHeight σ B + σ.length B = speciesHeight σ A := by
  have hBc := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ A)
  have hpar := σ.isHierarchy.parentCluster_eq_of_mem_childClusters hA hB
  have hset : σ.clusters.filter (fun C => B ⊆ C ∧ C ≠ univ) =
      insert B (σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hC, hBC, hCu⟩
      by_cases e : C = B
      · exact Or.inl e
      · exact Or.inr ⟨hC, hpar ▸ parentCluster_subset hC (ssubset_of_subset_of_ne hBC
          (Ne.symm e)), hCu⟩
    · rintro (rfl | ⟨hC, hAC, hCu⟩)
      · exact ⟨hBc.1, subset_rfl, hBu⟩
      · exact ⟨hC, hBc.2.1.subset.trans hAC, hCu⟩
  have hBnot : B ∉ σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ := by
    simp only [Finset.mem_filter, not_and]
    intro _ hAB
    exact absurd hAB (not_subset_of_ssubset hBc.2.1)
  unfold speciesHeight
  rw [hset, Finset.sum_insert hBnot]
  ring

/-- The top of the population of a child of `A` is the height of `A`. -/
theorem populationTop_of_mem_childClusters (σ : SpeciesTree X) {A B : Finset X}
    (hA : A ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters A) :
    populationTop σ B = (speciesHeight σ A : WithTop ℝ) := by
  have hBc := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ A)
  rw [populationTop, ite_eq_right hBu, speciesHeight_add_length σ hA hB]

/-- The height of the most recent common ancestor in the species tree is monotone. -/
theorem speciesHeight_mono (σ : SpeciesTree X) {S S' : Finset X} (h : S ⊆ S') :
    speciesHeight σ S ≤ speciesHeight σ S' := by
  unfold speciesHeight
  refine neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro B hB
    rw [mem_filter] at hB ⊢
    exact ⟨hB.1, h.trans hB.2.1, hB.2.2⟩
  · intro B hB _
    rw [mem_filter] at hB
    exact (σ.length_pos B hB.1 hB.2.2).le

/-- `T` fits the species tree `σ` below the cluster `A`: its taxa are in `A`, and each of its
nodes is no lower than the most recent common ancestor in `σ` of the taxa below it. -/
def FitsBelow (σ : SpeciesTree X) (A : Finset X) (T : TimedTree X) : Prop :=
  T.tree.leafSet ⊆ A ∧ ∀ C ∈ T.tree.clusters, speciesHeight σ C ≤ T.height C

/-- Two lineages fitting `σ` below `A` that coalesce in the population of `A` give a lineage
fitting `σ` below `A`. -/
theorem FitsBelow.join {σ : SpeciesTree X} {A : Finset X} {u v : TimedTree X} {s : ℝ}
    (hu : FitsBelow σ A u) (hv : FitsBelow σ A v) (hd : Disjoint u.tree.leafSet v.tree.leafSet)
    (hs : speciesHeight σ A ≤ s) : FitsBelow σ A (u.join v s) := by
  refine ⟨by rw [leafSet_join]; exact union_subset hu.1 hv.1, fun C hC => ?_⟩
  rw [clusters_join, mem_insert, mem_union] at hC
  rcases hC with rfl | hC | hC
  · rw [height_join_union]
    exact (speciesHeight_mono σ (union_subset hu.1 hv.1)).trans hs
  · rw [height_join_of_mem_left s hd hC]
    exact hu.2 C hC
  · rw [height_join_of_mem_right s hd hC]
    exact hv.2 C hC

/-- Fitting below a cluster is fitting below any larger set. -/
theorem FitsBelow.mono {σ : SpeciesTree X} {A B : Finset X} {T : TimedTree X}
    (h : FitsBelow σ B T) (hBA : B ⊆ A) : FitsBelow σ A T :=
  ⟨h.1.trans hBA, h.2⟩

/-- The node of a cluster is not above the top of its population. -/
theorem speciesHeight_le_populationTop (σ : SpeciesTree X) {A : Finset X} (hA : A ∈ σ.clusters) :
    ((speciesHeight σ A : ℝ) : WithTop ℝ) ≤ populationTop σ A := by
  unfold populationTop
  split_ifs with h
  · exact le_top
  · exact WithTop.coe_le_coe.2 (le_add_of_nonneg_right (σ.length_pos A hA h).le)

/-! ### The lineages entering and leaving a population -/

/-- The lineages entering the population of the cluster `A`: the lineage of its taxon if `A` is a
singleton, the lineages leaving its children otherwise. -/
def enteringLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    List (TimedTree X) :=
  (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
    (childClusters σ.clusters A).toList.flatMap fun B => mscLineages σ ω B

/-- **The population of `A`** runs Kingman's coalescent on the lineages entering it, read from its
own sources. -/
theorem mscLineages_eq_popRun (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    mscLineages σ ω A =
      popRun (populationTop σ A) (speciesHeight σ A) (enteringLineages σ ω A) (popSources ω A) := by
  rw [mscLineages, List.flatMap_subtype (fun _ _ => rfl), List.unattach_attach]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- The taxa of a concatenation of forests. -/
theorem lineageTaxa_flatMap {α : Type*} (l : List α) (f : α → List (TimedTree X)) :
    lineageTaxa (l.flatMap f) = l.flatMap fun a => lineageTaxa (f a) := by
  simp only [lineageTaxa, List.flatMap_assoc]

/-- The lineages leaving the population of a cluster carry each of its taxa exactly once. -/
theorem lineageTaxa_mscLineages_perm (σ : SpeciesTree X) (ω : MSCSources X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      (lineageTaxa (enteringLineages σ ω A)).Perm A.toList ∧
        (lineageTaxa (mscLineages σ ω A)).Perm A.toList := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  have hent : (lineageTaxa (enteringLineages σ ω A)).Perm A.toList := by
    by_cases h1 : A.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      rw [enteringLineages, σ.isHierarchy.childClusters_singleton x]
      simp [lineageTaxa, TimedTree.leaf, GeneTree.leaves]
    · have h2 : 2 ≤ A.card := by
        have := (σ.nonempty_of_mem A hA).card_pos
        omega
      rw [enteringLineages, ite_eq_right h1, List.nil_append, lineageTaxa_flatMap]
      have hperm : ((childClusters σ.clusters A).toList.flatMap fun B =>
          lineageTaxa (mscLineages σ ω B)).Perm
          ((childClusters σ.clusters A).toList.flatMap fun B => B.toList) := by
        refine List.Perm.flatMap_left _ fun B hB => ?_
        have hB' := Finset.mem_toList.1 hB
        have hBc := mem_childClusters.1 hB'
        exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1).2
      refine hperm.trans (List.perm_of_nodup_nodup_toFinset_eq ?_ (Finset.nodup_toList A) ?_)
      · refine List.nodup_flatMap.2 ⟨fun B _ => Finset.nodup_toList B, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
        intro B C hB hC hBC
        rw [Function.onFun, List.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters
          (Finset.mem_toList.1 hB) (Finset.mem_toList.1 hC) hBC) (Finset.mem_toList.1 hx)
          (Finset.mem_toList.1 hy)
      · ext x
        simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_toList]
        constructor
        · rintro ⟨B, hB, hx⟩
          exact (mem_childClusters.1 hB).2.1.subset hx
        · intro hx
          obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hx
          exact ⟨B, hB, hxB⟩
  refine ⟨hent, ?_⟩
  rw [mscLineages_eq_popRun]
  exact (lineageTaxa_coalesceIn_perm _ _ _ _ _ _).trans hent

/-- The lineages entering a population have distinct taxa. -/
theorem validForest_enteringLineages (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X}
    (hA : A ∈ σ.clusters) : ValidForest (enteringLineages σ ω A) :=
  ((lineageTaxa_mscLineages_perm σ ω _ rfl hA).1.nodup_iff).2 (Finset.nodup_toList A)

/-- The lineages leaving a population have distinct taxa. -/
theorem validForest_mscLineages (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X}
    (hA : A ∈ σ.clusters) : ValidForest (mscLineages σ ω A) :=
  ((lineageTaxa_mscLineages_perm σ ω _ rfl hA).2.nodup_iff).2 (Finset.nodup_toList A)

omit [Fintype X] in
/-- A lineage without marked taxon restricts to nothing. -/
theorem restrictLineage_eq_none {Y : Type*} [DecidableEq Y] {g : X → Option Y} (c : ℝ)
    {T : TimedTree X} (h : ∀ x ∈ T.tree.leaves, g x = none) : restrictLineage g c T = none := by
  have hl := leaves_restrictLineage g c T
  rw [List.filterMap_eq_nil_iff.2 h] at hl
  rcases e : restrictLineage g c T with _ | T'
  · rfl
  · rw [e] at hl
    exact absurd hl T'.tree.leaves_ne_nil

/-- The lineages leaving the population of a cluster without marked taxon restrict to nothing. -/
theorem restrictLineages_mscLineages_eq_nil {Y : Type*} [DecidableEq Y] {g : X → Option Y}
    (c : ℝ) (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X} (hA : A ∈ σ.clusters)
    (h : ∀ x ∈ A, g x = none) : restrictLineages g c (mscLineages σ ω A) = [] := by
  rw [restrictLineages, List.filterMap_eq_nil_iff]
  intro T hT
  refine restrictLineage_eq_none c fun x hx => h x ?_
  have := (lineageTaxa_mscLineages_perm σ ω _ rfl hA).2.mem_iff.1
    (List.mem_flatMap.2 ⟨T, hT, hx⟩)
  exact Finset.mem_toList.1 this

/-! ### Dependence on the sources -/

/-- The lineages leaving the population of `A` depend only on the sources of the populations of
the clusters contained in `A`. -/
theorem mscLineages_congr (σ : SpeciesTree X) {ω ω' : MSCSources X} :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      (∀ B ∈ σ.clusters, B ⊆ A → popSources ω B = popSources ω' B) →
      enteringLineages σ ω A = enteringLineages σ ω' A ∧
        mscLineages σ ω A = mscLineages σ ω' A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA h
  have hent : enteringLineages σ ω A = enteringLineages σ ω' A := by
    unfold enteringLineages
    congr 1
    refine List.flatMap_congr fun B hB => ?_
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1
      fun C hC hCB => h C hC (hCB.trans hBc.2.1.subset)).2
  refine ⟨hent, ?_⟩
  rw [mscLineages_eq_popRun, mscLineages_eq_popRun, hent, h A hA subset_rfl]

/-- The lineages entering the population of `A` do not depend on its sources. -/
theorem enteringLineages_congr (σ : SpeciesTree X) {ω ω' : MSCSources X} {A : Finset X}
    (h : ∀ B ∈ σ.clusters, B ⊂ A → popSources ω B = popSources ω' B) :
    enteringLineages σ ω A = enteringLineages σ ω' A := by
  unfold enteringLineages
  congr 1
  refine List.flatMap_congr fun B hB => ?_
  have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
  exact (mscLineages_congr σ _ rfl hBc.1
    fun C hC hCB => h C hC (lt_of_le_of_lt hCB hBc.2.1)).2

/-! ### Validity of the lineages leaving each population -/

/-- The lineages entering the population of the cluster `A`. -/
theorem mscLineages_eq (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    mscLineages σ ω A = coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A)
      (speciesHeight σ A)
      ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
        (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1) := by
  rw [mscLineages]

/-- The taxa of the children of a cluster with at least two taxa, listed child by child, are the
taxa of the cluster. -/
theorem perm_flatMap_childClusters (σ : SpeciesTree X) {A : Finset X} (hA2 : 2 ≤ A.card) :
    ((childClusters σ.clusters A).toList.attach.flatMap fun B => B.1.toList).Perm A.toList := by
  have hch : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
      B.1 ∈ childClusters σ.clusters A := fun B => mem_toList.1 B.2
  have hnd : ((childClusters σ.clusters A).toList.attach.flatMap
      fun B => B.1.toList).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun B _ => nodup_toList _, ?_⟩
    refine List.nodup_attach.2 (nodup_toList _) |>.pairwise_of_forall_ne fun B _ C _ hBC => ?_
    have hne : B.1 ≠ C.1 := fun h => hBC (Subtype.ext h)
    have hd := σ.isHierarchy.disjoint_of_mem_childClusters (hch B) (hch C) hne
    intro x hxB hxC
    exact disjoint_left.1 hd (mem_toList.1 hxB) (mem_toList.1 hxC)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd (nodup_toList A) ?_
  rw [toList_toFinset]
  ext x
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_attach, true_and, mem_toList,
    Subtype.exists]
  constructor
  · rintro ⟨B, hB, hxB⟩
    exact (mem_childClusters.1 hB).2.1.subset hxB
  · intro hx
    obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters hA2 hx
    exact ⟨B, hB, hxB⟩

/-- **The lineages leaving a population.** When the waiting times are nonnegative, the lineages
leaving the population of a cluster `A` are built, fit `σ` below `A`, leave no higher than the top
of the population, and their taxa are those of `A`. -/
theorem mscLineages_spec (σ : SpeciesTree X) {ω : MSCSources X} (hw : ∀ A n, 0 ≤ ω.wait A n)
    (A : Finset X) (hA : A ∈ σ.clusters) :
    ∃ t' : ℝ, (t' : WithTop ℝ) ≤ populationTop σ A ∧
      BuiltLineagesAt (FitsBelow σ A) (mscLineages σ ω A) t' ∧
      (lineageTaxa (mscLineages σ ω A)).Perm A.toList := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  set ent := (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
    else []) ++ (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1
    with hent_def
  have hent : BuiltLineagesAt (FitsBelow σ A) ent (speciesHeight σ A) ∧
      (lineageTaxa ent).Perm A.toList := by
    by_cases hA1 : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
      have hnil : ((childClusters σ.clusters {x}).toList.attach.flatMap
          fun B => mscLineages σ ω B.1) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun B _ => absurd B.2 fun h => ?_
        have key : ∀ C, C ∉ childClusters σ.clusters {x} := by
          rw [σ.isHierarchy.childClusters_singleton x]
          exact fun C => notMem_empty C
        exact key _ (mem_toList.1 h)
      rw [hent_def, ite_eq_left hA1, hnil, List.append_nil, toList_singleton, List.map_singleton]
      refine ⟨⟨fun T hT => ?_, by simp [lineageTaxa, GeneTree.leaves]⟩, by
        simp [lineageTaxa, GeneTree.leaves]⟩
      rw [List.mem_singleton] at hT
      subst hT
      refine ⟨.leaf x _, le_rfl, ?_, ?_⟩
      · simp [GeneTree.leafSet_leaf]
      · intro C hC
        simp only [tree_leaf, GeneTree.clusters, mem_singleton] at hC
        subst hC
        exact le_rfl
    · have hA2 : 2 ≤ A.card := by
        have := card_pos.2 (σ.nonempty_of_mem A hA)
        omega
      rw [hent_def, ite_eq_right hA1, List.nil_append]
      -- the children of `A`, with the lineages leaving them
      have hch : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          B.1 ∈ childClusters σ.clusters A := fun B => mem_toList.1 B.2
      have hIH : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          ∃ t' : ℝ, (t' : WithTop ℝ) ≤ populationTop σ B.1 ∧
            BuiltLineagesAt (FitsBelow σ B.1) (mscLineages σ ω B.1) t' ∧
            (lineageTaxa (mscLineages σ ω B.1)).Perm B.1.toList := fun B =>
        ih _ (hn ▸ card_lt_card (mem_childClusters.1 (hch B)).2.1) B.1
          (mem_childClusters.1 (hch B)).1 rfl
      have htop : ∀ B : {B // B ∈ (childClusters σ.clusters A).toList},
          populationTop σ B.1 = ((speciesHeight σ A : ℝ) : WithTop ℝ) := by
        intro B
        have hBu : B.1 ≠ univ := fun h => (mem_childClusters.1 (hch B)).2.1.ne
          (Subset.antisymm (mem_childClusters.1 (hch B)).2.1.subset (h ▸ subset_univ A))
        rw [populationTop, ite_eq_right hBu, speciesHeight_add_length σ hA (hch B)]
      have hperm : (lineageTaxa ((childClusters σ.clusters A).toList.attach.flatMap
          fun B => mscLineages σ ω B.1)).Perm
          ((childClusters σ.clusters A).toList.attach.flatMap fun B => B.1.toList) := by
        rw [lineageTaxa, List.flatMap_assoc]
        exact List.Perm.flatMap_left _ fun B _ => (hIH B).choose_spec.2.2
      have hA' := perm_flatMap_childClusters σ hA2
      refine ⟨⟨fun T hT => ?_, (hperm.trans hA').nodup_iff.2 (nodup_toList A)⟩, hperm.trans hA'⟩
      obtain ⟨B, -, hTB⟩ := List.mem_flatMap.1 hT
      obtain ⟨t', ht', hB, -⟩ := hIH B
      obtain ⟨hTb, hTt, hTf⟩ := hB.1 T hTB
      rw [htop B, WithTop.coe_le_coe] at ht'
      exact ⟨hTb, hTt.trans ht', hTf.mono (mem_childClusters.1 (hch B)).2.1.subset⟩
  rw [mscLineages_eq, ← hent_def]
  obtain ⟨t', ht', h', hperm⟩ := coalesceIn_builtLineagesAt (hw A) (ω.pick A)
    (populationTop σ A) (P := FitsBelow σ A) (t₀ := speciesHeight σ A)
    (fun u v s hu hv hd _ _ hs => hu.join hv hd hs) ent.length hent.1 le_rfl
    (speciesHeight_le_populationTop σ hA)
  exact ⟨t', ht', h', hperm.trans hent.2⟩

/-! ### The gene tree -/

/-- **The gene tree is valid.** When the waiting times are nonnegative, the gene tree
`mscGeneTree σ ω` is built by joins at heights growing towards the root, its taxa are all the taxa,
and each of its nodes is no lower than the most recent common ancestor in `σ` of the taxa below
it. -/
theorem mscGeneTree_spec (σ : SpeciesTree X) {ω : MSCSources X} (hw : ∀ A n, 0 ≤ ω.wait A n) :
    (mscGeneTree σ ω).Built ∧ (mscGeneTree σ ω).tree.leafSet = univ ∧
      ∀ C ∈ (mscGeneTree σ ω).tree.clusters, speciesHeight σ C ≤ (mscGeneTree σ ω).height C := by
  obtain ⟨t', -, hb, hperm⟩ := mscLineages_spec σ hw univ σ.univ_mem
  have hX := σ.nonempty_of_mem univ σ.univ_mem
  have hne : mscLineages σ ω univ ≠ [] := by
    intro h
    rw [h] at hperm
    have := hperm.length_eq
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 hX).ne'
  have hlen : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq] at hne ⊢
    rw [populationTop, ite_eq_left rfl] at hne ⊢
    refine length_coalescePopulation_top _ _ _ fun h => hne ?_
    rw [h]
    rfl
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 hlen
  have hg : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  rw [hg]
  rw [hT] at hb hperm
  obtain ⟨hTb, -, hTf⟩ := hb.1 T List.mem_cons_self
  refine ⟨hTb, ?_, hTf.2⟩
  have := List.toFinset_eq_of_perm _ _ hperm
  simp only [lineageTaxa, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    toList_toFinset] at this
  exact this

/-- `mscGeneTree_spec` holds almost surely. -/
theorem ae_mscGeneTree_spec (σ : SpeciesTree X) :
    ∀ᵐ ω ∂(mscSourcesLaw X), (mscGeneTree σ ω).Built ∧ (mscGeneTree σ ω).tree.leafSet = univ ∧
      ∀ C ∈ (mscGeneTree σ ω).tree.clusters, speciesHeight σ C ≤ (mscGeneTree σ ω).height C := by
  filter_upwards [ae_mscWait_nonneg] with ω hω using mscGeneTree_spec σ hω

/-- The taxa of the gene tree are all the taxa, each at one leaf, whatever the sources. -/
theorem mscGeneTree_leaves (σ : SpeciesTree X) (ω : MSCSources X) :
    (mscGeneTree σ ω).tree.leaves.Nodup ∧ (mscGeneTree σ ω).tree.leafSet = univ := by
  have hperm := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).2
  have hX := σ.nonempty_of_mem univ σ.univ_mem
  have hne : mscLineages σ ω univ ≠ [] := by
    intro h
    rw [h] at hperm
    have := hperm.length_eq
    simp only [lineageTaxa, List.flatMap_nil, List.length_nil, length_toList] at this
    exact absurd this.symm (card_pos.2 hX).ne'
  have hlen : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq] at hne ⊢
    rw [populationTop, ite_eq_left rfl] at hne ⊢
    refine length_coalescePopulation_top _ _ _ fun h => hne ?_
    rw [h]
    rfl
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.1 hlen
  have hg : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  rw [hg]
  rw [hT] at hperm
  simp only [lineageTaxa, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hperm
  refine ⟨hperm.nodup_iff.2 (nodup_toList _), ?_⟩
  have := List.toFinset_eq_of_perm _ _ hperm
  rw [toList_toFinset] at this
  exact this

/-! ### Measurability -/

omit [DecidableEq X] in
/-- The waiting times read by the construction are measurable functions of the sources. -/
theorem measurable_mscWait (A : Finset X) (n : ℕ) :
    Measurable fun ω : MSCSources X => ω.wait A n := by
  unfold MSCSources.wait
  by_cases h : 2 ≤ n ∧ n - 2 < Fintype.card X
  · simp only [h, and_self, dite_true]
    fun_prop
  · simp only [h, dite_false]
    exact measurable_const

omit [DecidableEq X] in
/-- The choices of the coalescing pairs read by the construction have measurable fibers. -/
theorem measurableSet_mscPick (A : Finset X) (n m : ℕ) :
    MeasurableSet {ω : MSCSources X | ω.pick A n = m} := by
  unfold MSCSources.pick
  by_cases h : 2 ≤ n ∧ n - 2 < Fintype.card X
  · simp only [h, and_self, dite_true]
    exact ((measurable_of_countable fun i : Fin _ => (i : ℕ)).comp (measurable_mscPair A _))
      (measurableSet_singleton m)
  · simp only [h, dite_false]
    exact MeasurableSet.const _

/-- The lineages entering and leaving a population are good functions of the sources of the
populations. -/
theorem goodForest_mscLineages (σ : SpeciesTree X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
        enteringLineages σ (ofPopSources η) A) ∧
      GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
        mscLineages σ (ofPopSources η) A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  obtain ⟨x, -⟩ := σ.nonempty_of_mem A hA
  have hent : GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
      enteringLineages σ (ofPopSources η) A) := by
    unfold enteringLineages
    refine (GoodForest.const _).append (GoodForest.flatMap _ fun B hB => ?_)
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1).2
  refine ⟨hent, ?_⟩
  simp_rw [mscLineages_eq_popRun]
  exact GoodForest.popRun (measurable_pi_apply A) _ x measurable_const hent

end Phylogenetics
