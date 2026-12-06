module

public import Phylogenetics.MSC.Times.Marginal
public import Phylogenetics.MSC.Basic
public import Phylogenetics.Coalescent.Times.Topology

/-!
# The topology of the gene tree under the multispecies coalescent with coalescence times

Under the multispecies coalescent with coalescence times on a species tree `σ` (Rannala and Yang
2003), with one lineage per taxon, the clusters of the gene tree `mscGeneTree σ ω` have the law
`SpeciesTree.rootedDist σ id` of the multispecies coalescent on gene tree topologies
(`Phylogenetics.MSC.Defs`): the two versions of the model agree on topologies, for every species
tree, binary or not.

[B. Rannala, Z. Yang, *Bayes estimation of species divergence times and ancestral population sizes
using DNA sequences from multiple loci*, Genetics 164 (2003) 1645–1656]

## Main results

* `SpeciesTree.mscSourcesLaw_clusters_mscGeneTree`, `SpeciesTree.measureReal_clusters_mscGeneTree`:
  the probability that the gene tree has the clusters `G` is `σ.rootedDist id G`.
* `SpeciesTree.map_clusters_mscGeneTree`: the law of the clusters of the gene tree is the measure
  with the masses `σ.rootedDist id G`.
* `SpeciesTree.mscSourcesLaw_unroot_clusters_mscGeneTree`: the unrooted topology of the gene tree
  has the law `σ.unrootedDist id`.
* `SpeciesTree.measure_clusters_mscLineages`: the clusters of the forest leaving the population of
  a cluster `A` of `σ` have the law `forestDist σ.clusters σ.length id A`.

## Proof

By induction on the clusters `A` of `σ`, under independent sources for the populations.

1. The forest entering the population of `A` is the lineage of its taxon at a leaf, and otherwise
   the union of the forests leaving its children. These depend on the sources of disjoint sets of
   populations, so they are independent (`measure_biInter_eq_prod_of_dependsOn`), and the clusters
   entering the population have the law `enteringDist`.
2. In the population of `A`, Kingman's coalescent with times runs on the forest entering it for the
   length `σ.length A` of its branch, or forever above the root: the clusters leaving it have the
   law of `populationKernel` (`kingmanLaw_clusters`, `kingmanLaw_top_clusters`).
3. `forestDist` is the entering law pushed through `populationKernel`
   (`forestDist_eq_sum_entering`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phylogenetics

/-! ### The clusters of the forests entering and leaving a population -/

section Lists

variable {Z : Type*} [DecidableEq Z]

/-- The clusters of the lineages concatenated along a finite set are the union of their
clusters. -/
theorem forestObs_flatMap_clusters {α : Type*} [DecidableEq α] (T : Finset α)
    (f : α → List (TimedTree Z)) :
    (forestObs (T.toList.flatMap f)).1.2 = T.sup fun a => (forestObs (f a)).1.2 := by
  induction T using Finset.induction_on with
  | empty => simp [forestObs_nil]
  | insert a T ha ih =>
    rw [forestObs_flatMap_insert ha, sup_insert, ← ih]
    rfl

end Lists

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The clusters of the forest leaving the population of a cluster contain the singletons of its
taxa. -/
theorem singleton_mem_forestObs_mscLineages (σ : SpeciesTree X) (ω : MSCSources X)
    {A : Finset X} (hA : A ∈ σ.clusters) {x : X} (hx : x ∈ A) :
    {x} ∈ (forestObs (mscLineages σ ω A)).1.2 := by
  have hmem : x ∈ lineageTaxa (mscLineages σ ω A) :=
    (lineageTaxa_mscLineages_perm σ ω _ rfl hA).2.mem_iff.2 (mem_toList.2 hx)
  rw [lineageTaxa, List.mem_flatMap] at hmem
  obtain ⟨T, hT, hxT⟩ := hmem
  exact mem_forestObs_clusters.2 ⟨T, hT,
    GeneTree.singleton_mem_clusters (GeneTree.mem_leafSet.2 hxT)⟩

/-- The clusters of the forest entering the population of a cluster `A`: those of the forests
leaving its children, with the singletons of its taxa. -/
theorem forestObs_enteringLineages_clusters (σ : SpeciesTree X) (ω : MSCSources X)
    {A : Finset X} (hA : A ∈ σ.clusters) :
    (forestObs (enteringLineages σ ω A)).1.2 =
      univ.sup (fun B : childClusters σ.clusters A => (forestObs (mscLineages σ ω B)).1.2) ∪
        sampledForest id A := by
  rw [univ_eq_attach, sup_attach (childClusters σ.clusters A)
    (fun B => (forestObs (mscLineages σ ω B)).1.2)]
  by_cases h1 : A.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    rw [enteringLineages_singleton, forestObs_singleton, sampledForest_id,
      σ.isHierarchy.childClusters_singleton x]
    simp [GeneTree.clusters]
  · have h2 : 2 ≤ A.card := by
      have := (σ.nonempty_of_mem A hA).card_pos
      omega
    rw [enteringLineages, ite_eq_right h1, List.nil_append, forestObs_flatMap_clusters,
      eq_comm, union_eq_left, sampledForest_id]
    intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hx
    exact mem_sup.2 ⟨B, hB, singleton_mem_forestObs_mscLineages σ ω (mem_childClusters.1 hB).1 hxB⟩

/-- The clusters of the gene tree are those of the forest leaving the root population. -/
theorem clusters_mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) :
    (mscGeneTree σ ω).tree.clusters = (forestObs (mscLineages σ ω univ)).1.2 := by
  obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
  rw [mscGeneTree, hT, forestObs_singleton]
  rfl

/-! ### The laws of the clusters -/

/-- The clusters of the forest leaving the population of a cluster are a measurable function of the
sources of the populations. -/
theorem measurable_clusters_mscLineages (σ : SpeciesTree X) {A : Finset X} (hA : A ∈ σ.clusters) :
    Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      (forestObs (mscLineages σ (ofPopSources η) A)).1.2 :=
  (measurable_snd.comp measurable_fst).comp
    (GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl hA).2)

/-- **The forests leaving the children of a cluster are independent**: under independent sources
for the populations, the probability that the forests leaving the children of `A` have the
clusters `f B` is the product of the probabilities for each child. -/
theorem measure_iInter_clusters_mscLineages (σ : SpeciesTree X) {A : Finset X}
    (f : childClusters σ.clusters A → Finset (Finset X)) :
    (Measure.pi fun _ : Finset X => popLaw (Fintype.card X))
        {η | ∀ B : childClusters σ.clusters A,
          (forestObs (mscLineages σ (ofPopSources η) B)).1.2 = f B} =
      ∏ B : childClusters σ.clusters A, (Measure.pi fun _ : Finset X => popLaw (Fintype.card X))
        {η | (forestObs (mscLineages σ (ofPopSources η) B)).1.2 = f B} := by
  have hset : {η : Finset X → PopSources (Fintype.card X) |
      ∀ B : childClusters σ.clusters A,
        (forestObs (mscLineages σ (ofPopSources η) B)).1.2 = f B} =
      ⋂ B ∈ (univ : Finset (childClusters σ.clusters A)),
        {η | (forestObs (mscLineages σ (ofPopSources η) B)).1.2 = f B} := by
    ext η
    simp
  rw [hset]
  refine measure_biInter_eq_prod_of_dependsOn univ
    (fun B _ => measurable_clusters_mscLineages σ (mem_childClusters.1 B.2).1
      (measurableSet_singleton (f B)))
    (fun B => σ.clusters.filter (· ⊆ (B : Finset X))) ?_ ?_
  · -- the children of `A` contain disjoint sets of clusters
    intro B _ B' _ hBB'
    rw [Finset.disjoint_left]
    intro C hC hC'
    obtain ⟨y, hy⟩ := σ.nonempty_of_mem C (mem_filter.1 hC).1
    exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters B.2 B'.2
      (fun h => hBB' (Subtype.ext h))) ((mem_filter.1 hC).2 hy) ((mem_filter.1 hC').2 hy)
  · -- the forest leaving a child depends only on the populations below it
    intro B _ x y hxy hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← hx, (mscLineages_congr σ (ω := ofPopSources y) (ω' := ofPopSources x) _ rfl
      (mem_childClusters.1 B.2).1 fun C hC hCB => ?_).2]
    simp only [popSources_ofPopSources]
    exact (hxy C (mem_filter.2 ⟨hC, hCB⟩)).symm

/-- `SpeciesTree.measure_clusters_mscLineages`, by induction on the number `n` of taxa of the
cluster. -/
private theorem SpeciesTree.measure_clusters_mscLineages_of_card (σ : SpeciesTree X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters → ∀ G : Finset (Finset X),
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X))
          {η | (forestObs (mscLineages σ (ofPopSources η) A)).1.2 = G} =
        ENNReal.ofReal (forestDist σ.clusters σ.length id A G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA' hA G
  have : Nonempty X := ⟨(σ.nonempty_of_mem A hA).choose⟩
  set μ := Measure.pi fun _ : Finset X => popLaw (Fintype.card X) with hμ
  have hlen : ∀ B ∈ σ.clusters, B ≠ univ → 0 ≤ σ.length B := fun B hB hBu =>
    (σ.length_pos B hB hBu).le
  -- the clusters entering the population of `A`
  set Ent : (Finset X → PopSources (Fintype.card X)) → Finset (Finset X) := fun η =>
    (forestObs (enteringLineages σ (ofPopSources η) A)).1.2 with hEnt
  have hEntm : Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      forestObs (enteringLineages σ (ofPopSources η) A) :=
    GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl hA).1
  have hEm : Measurable Ent := (measurable_snd.comp measurable_fst).comp hEntm
  have hent : ∀ F, μ {η | Ent η = F} =
      ENNReal.ofReal (enteringDist σ.clusters σ.length id A F) := by
    intro F
    set Cv : (Finset X → PopSources (Fintype.card X)) → childClusters σ.clusters A →
      Finset (Finset X) := fun η B => (forestObs (mscLineages σ (ofPopSources η) B)).1.2 with hCv
    have hCvm : Measurable Cv :=
      measurable_pi_iff.2 fun B => measurable_clusters_mscLineages σ (mem_childClusters.1 B.2).1
    have hset : {η | Ent η = F} = Cv ⁻¹' ↑(univ.filter fun f : childClusters σ.clusters A →
        Finset (Finset X) => univ.sup f ∪ sampledForest id A = F) := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, coe_filter, mem_univ, true_and, hEnt, hCv]
      rw [forestObs_enteringLineages_clusters σ _ hA]
    rw [hset, ← sum_measure_preimage_singleton _ fun f _ => hCvm (measurableSet_singleton f),
      enteringDist, sum_filter, ENNReal.ofReal_sum_of_nonneg fun f _ => by
        split_ifs
        · exact prod_nonneg fun B _ => σ.forestDist_nonneg_of_mem id (mem_childClusters.1 B.2).1 _
        · exact le_rfl]
    refine sum_congr rfl fun f _ => ?_
    split_ifs
    · have hfib : Cv ⁻¹' {f} = {η | ∀ B : childClusters σ.clusters A,
          (forestObs (mscLineages σ (ofPopSources η) B)).1.2 = f B} := by
        ext η
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hCv, funext_iff]
      rw [hfib, measure_iInter_clusters_mscLineages σ f, ENNReal.ofReal_prod_of_nonneg fun B _ =>
        σ.forestDist_nonneg_of_mem id (mem_childClusters.1 B.2).1 _]
      refine prod_congr rfl fun B _ => ?_
      have hB := mem_childClusters.1 B.2
      exact ih B.1.card (hA' ▸ card_lt_card hB.2.1) rfl hB.1 (f B)
    · simp
  -- the population of `A`
  have hS := measurableSet_clusters_eq (Y := X) G
  have hleave : μ {η | (forestObs (mscLineages σ (ofPopSources η) A)).1.2 = G} =
      (μ.map fun η => forestObs (mscLineages σ (ofPopSources η) A)) {o | o.1.2 = G} := by
    rw [Measure.map_apply (GoodForest.measurable_forestObs (goodForest_mscLineages σ _ rfl hA).2)
      hS]
    rfl
  rw [hleave, map_forestObs_mscLineages σ hA, Measure.bind_apply hS
    (measurable_kingmanLaw _ _).aemeasurable, enteringForestLaw,
    lintegral_map (f := fun o => kingmanLaw (speciesHeight σ A) (populationTop σ A) o
      {o | o.1.2 = G}) (Measurable.kingmanLaw_apply measurable_const measurable_id _ hS) hEntm]
  -- Kingman's coalescent in the population, on the clusters
  have hpop : ∀ η, kingmanLaw (speciesHeight σ A) (populationTop σ A)
      (forestObs (enteringLineages σ (ofPopSources η) A)) {o | o.1.2 = G} =
      ENNReal.ofReal (populationKernel σ.length A (Ent η) G) := by
    intro η
    have ho : (forestObs (enteringLineages σ (ofPopSources η) A)).Realizable :=
      ⟨_, validForest_enteringLineages σ _ hA, rfl⟩
    unfold populationTop populationKernel
    split_ifs with hAu
    · exact kingmanLaw_top_clusters ho _ G
    · exact kingmanLaw_clusters ho _ (hlen A hA hAu) G
  have hmap := lintegral_map (μ := μ)
    (f := fun F => ENNReal.ofReal (populationKernel σ.length A F G))
    (measurable_of_countable _) hEm
  rw [lintegral_congr hpop, ← hmap, lintegral_fintype, forestDist_eq_sum_entering,
    ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun F _ => ?_
    rw [Measure.map_apply hEm (measurableSet_singleton F),
      show Ent ⁻¹' {F} = {η | Ent η = F} from rfl, hent F]
    by_cases hE : enteringDist σ.clusters σ.length id A F = 0
    · simp [hE]
    · rw [mul_comm,
        ← ENNReal.ofReal_mul (enteringDist_nonneg_of_ne_univ σ.isHierarchy hlen id A F)]
  · -- the terms are nonnegative
    intro F _
    by_cases hE : enteringDist σ.clusters σ.length id A F = 0
    · rw [hE, zero_mul]
    · exact mul_nonneg (enteringDist_nonneg_of_ne_univ σ.isHierarchy hlen id A F)
        (populationKernel_nonneg (hlen A hA)
          (enteringDist_support σ.isHierarchy σ.length id hE).1 G)

/-- **The forest leaving the population of a cluster.** Under independent sources for the
populations, the clusters of the forest leaving the population of a cluster `A` of `σ` have the law
`forestDist σ.clusters σ.length id A` of the multispecies coalescent on topologies. -/
theorem SpeciesTree.measure_clusters_mscLineages (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ σ.clusters) (G : Finset (Finset X)) :
    (Measure.pi fun _ : Finset X => popLaw (Fintype.card X))
        {η | (forestObs (mscLineages σ (ofPopSources η) A)).1.2 = G} =
      ENNReal.ofReal (forestDist σ.clusters σ.length id A G) :=
  σ.measure_clusters_mscLineages_of_card _ rfl hA G

/-! ### The gene tree -/

/-- The clusters of the gene tree are a measurable function of the sources. -/
theorem measurable_clusters_mscGeneTree (σ : SpeciesTree X) :
    Measurable fun ω : MSCSources X => (mscGeneTree σ ω).tree.clusters := by
  have e : (fun ω : MSCSources X => (mscGeneTree σ ω).tree.clusters) =
      (fun η => (forestObs (mscLineages σ (ofPopSources η) univ)).1.2) ∘
        fun ω A => popSources ω A := by
    funext ω
    rw [Function.comp_apply, ofPopSources_popSources, clusters_mscGeneTree]
  rw [e]
  exact (measurable_clusters_mscLineages σ σ.univ_mem).comp
    measurePreserving_popSources.measurable

/-- **The topology of the gene tree under the multispecies coalescent with coalescence times.**
Under the multispecies coalescent with coalescence times on the species tree `σ` (Rannala and Yang
2003), with one lineage per taxon, the probability that the gene tree has the clusters `G` is
`σ.rootedDist id G`, its probability under the multispecies coalescent on topologies. -/
theorem SpeciesTree.mscSourcesLaw_clusters_mscGeneTree (σ : SpeciesTree X)
    (G : Finset (Finset X)) :
    mscSourcesLaw X {ω | (mscGeneTree σ ω).tree.clusters = G} =
      ENNReal.ofReal (σ.rootedDist id G) := by
  have hset : {ω | (mscGeneTree σ ω).tree.clusters = G} = (fun ω A => popSources ω A) ⁻¹'
      {η | (forestObs (mscLineages σ (ofPopSources η) univ)).1.2 = G} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ofPopSources_popSources, clusters_mscGeneTree]
  rw [hset, measurePreserving_popSources.measure_preimage
    (s := {η | (forestObs (mscLineages σ (ofPopSources η) univ)).1.2 = G})
    (measurable_clusters_mscLineages σ σ.univ_mem (measurableSet_singleton G)).nullMeasurableSet]
  exact σ.measure_clusters_mscLineages σ.univ_mem G

/-- `SpeciesTree.mscSourcesLaw_clusters_mscGeneTree`, with real probabilities:
`P(clusters of the gene tree = G) = σ.rootedDist id G`. -/
theorem SpeciesTree.measureReal_clusters_mscGeneTree (σ : SpeciesTree X)
    (G : Finset (Finset X)) :
    (mscSourcesLaw X).real {ω | (mscGeneTree σ ω).tree.clusters = G} = σ.rootedDist id G := by
  rw [measureReal_def, σ.mscSourcesLaw_clusters_mscGeneTree G,
    ENNReal.toReal_ofReal (show 0 ≤ σ.rootedDist id G from
      σ.forestDist_nonneg_of_mem id σ.univ_mem G)]

/-- **The law of the topology of the gene tree** under the multispecies coalescent with coalescence
times on `σ`: the measure on gene tree topologies with the masses `σ.rootedDist id G`. -/
theorem SpeciesTree.map_clusters_mscGeneTree (σ : SpeciesTree X) :
    (mscSourcesLaw X).map (fun ω => (mscGeneTree σ ω).tree.clusters) =
      ∑ G, ENNReal.ofReal (σ.rootedDist id G) • Measure.dirac G := by
  refine Measure.ext_of_singleton fun G => ?_
  rw [Measure.map_apply (measurable_clusters_mscGeneTree σ) (measurableSet_singleton G),
    show (fun ω => (mscGeneTree σ ω).tree.clusters) ⁻¹' {G} =
      {ω | (mscGeneTree σ ω).tree.clusters = G} from rfl,
    σ.mscSourcesLaw_clusters_mscGeneTree G, sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton G), smul_eq_mul]
  rw [sum_eq_single G]
  · simp
  · intro G' _ hG'
    simp [Set.indicator, hG']
  · simp

/-- **The unrooted topology of the gene tree** under the multispecies coalescent with coalescence
times on `σ` has the law `σ.unrootedDist id`. -/
theorem SpeciesTree.mscSourcesLaw_unroot_clusters_mscGeneTree (σ : SpeciesTree X)
    (T : Finset (Finset X)) :
    mscSourcesLaw X {ω | unroot (mscGeneTree σ ω).tree.clusters = T} =
      ENNReal.ofReal (σ.unrootedDist id T) := by
  have hset : {ω | unroot (mscGeneTree σ ω).tree.clusters = T} =
      (fun ω => (mscGeneTree σ ω).tree.clusters) ⁻¹' ↑(univ.filter fun G => unroot G = T) := by
    ext ω
    simp
  rw [hset, ← sum_measure_preimage_singleton _ fun G _ =>
      measurable_clusters_mscGeneTree σ (measurableSet_singleton G),
    SpeciesTree.unrootedDist, ← sum_filter, ENNReal.ofReal_sum_of_nonneg fun G _ =>
      (show 0 ≤ σ.rootedDist id G from σ.forestDist_nonneg_of_mem id σ.univ_mem G)]
  exact sum_congr rfl fun G _ => σ.mscSourcesLaw_clusters_mscGeneTree G

end Phylogenetics
