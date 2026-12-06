module

public import Phylogenetics.MSC.Times.Basic
public import Phylogenetics.Coalescent.Times.Kingman
public import Mathlib.Probability.IdentDistrib

/-!
# Marginalization of the multispecies coalescent with coalescence times

Under the multispecies coalescent with coalescence times on a species tree `σ` on `X` (Rannala and
Yang 2003), the gene tree that the gene tree induces on a set of taxa, with its heights measured
from the most recent common ancestor of these taxa in `σ`, has the law of the gene tree of the
multispecies coalescent on the species tree that `σ` induces on them: the timed form of
`Phylogenetics.SpeciesTree.rootedDist_restrict`.

[B. Rannala, Z. Yang, *Bayes estimation of species divergence times and ancestral population sizes
using DNA sequences from multiple loci*, Genetics 164 (2003) 1645–1656]

* `SpeciesTree.IsInducedAlong τ σ e`: the species tree `τ` on `Y` is the species tree that `σ`
  induces along the embedding `e : Y ↪ X`. Its clusters are the nonempty preimages of the clusters
  of `σ`, and its nodes are at the heights in `σ` of the most recent common ancestors of their
  images, measured from that of `e(Y)`. The species tree `σ.restrict S` on a set `S` of taxa is one
  (`SpeciesTree.restrict_isInducedAlong`).

## Main results

* `SpeciesTree.IsInducedAlong.identDistrib_profile`: the gene tree induced along `e`
  (`TimedTree.induceAlong`), heights measured from the most recent common ancestor of `e(Y)` in
  `σ`, and the gene tree of the multispecies coalescent on `τ` have the same clusters and heights of
  their clusters (`TimedTree.profile`) in law.
* `SpeciesTree.identDistrib_profile_restrict`: the same for `σ.restrict S`, the gene tree induced on
  `S`, heights measured from the most recent common ancestor of `S`.

## Proof

Kingman's coalescent is consistent under sampling, population by population (Kingman 1982).

1. In one population, the forest of the marked lineages leaving it, run with all the lineages, has
   the law of Kingman's coalescent run on the marked lineages alone
   (`popLaw_map_restrictLineages_popRun`).
2. Two populations one above the other, with no marked lineage entering in between, run the
   coalescent of a single population for the total length (`kingmanLaw_bind_kingmanLaw`).
3. The sources of distinct populations are independent (`measurePreserving_popSources`). By
   induction on the clusters `A` of `σ`, the forest of the marked lineages leaving the population of
   `A` is the forest entering the population of the trace of `A` in `τ`, run through Kingman's
   coalescent up to the top of the population of `A` (`restrictedForestLaw_eq`). When the marked
   taxa below `A` come from several children of `A`, the trace of `A` is a node of `τ` whose
   children are the traces of these children, and their forests are independent.

[J. F. C. Kingman, *The coalescent*, Stochastic Process. Appl. 13 (1982) 235–248]
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Induced species trees -/

/-- The species tree `τ` on `Y` is induced by the species tree `σ` on `X` along the embedding
`e : Y ↪ X`: its clusters are the nonempty preimages of the clusters of `σ`, and the node of each of
its clusters `D` is at the height in `σ` of the most recent common ancestor of `e(D)`, measured
from that of `e(Y)`. -/
structure SpeciesTree.IsInducedAlong (τ : SpeciesTree Y) (σ : SpeciesTree X) (e : Y ↪ X) :
    Prop where
  mem_clusters : ∀ D, D ∈ τ.clusters ↔
    D.Nonempty ∧ ∃ A ∈ σ.clusters, A.preimage e e.injective.injOn = D
  speciesHeight_eq : ∀ D ∈ τ.clusters,
    speciesHeight τ D = speciesHeight σ (D.map e) - speciesHeight σ (univ.map e)

/-- The species tree `σ(S)` induced on a nonempty set `S` of taxa is induced along the inclusion of
`S`. -/
theorem SpeciesTree.restrict_isInducedAlong (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).IsInducedAlong σ (Function.Embedding.subtype (· ∈ S)) := by
  have hpre : ∀ A : Finset X, A.preimage (Function.Embedding.subtype (· ∈ S))
      (Function.Embedding.subtype (· ∈ S)).injective.injOn = A.subtype (· ∈ S) := by
    intro A
    ext y
    simp
  have hmap : ∀ D : Finset S, D.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
    intro D x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  have huniv : (univ : Finset S).map (Function.Embedding.subtype (· ∈ S)) = S := by
    rw [univ_eq_attach, attach_map_val]
  -- `D ⊆ A.subtype` is `e(D) ⊆ A`, and `A.subtype = univ` is `S ⊆ A`
  have hsub : ∀ (D : Finset S) (A : Finset X),
      D ⊆ A.subtype (· ∈ S) ↔ D.map (Function.Embedding.subtype (· ∈ S)) ⊆ A := by
    intro D A
    rw [← hpre, Finset.map_subset_iff_subset_preimage]
  have huniv' : ∀ A : Finset X, A.subtype (· ∈ S) = univ ↔ S ⊆ A := by
    intro A
    rw [← univ_subset_iff, hsub, huniv]
  refine ⟨fun D => ?_, fun D hD => ?_⟩
  · change D ∈ restrictClusters S σ.clusters ↔ _
    unfold restrictClusters
    simp only [mem_image, mem_filter, hpre]
    constructor
    · rintro ⟨A, ⟨hA, hAS⟩, rfl⟩
      refine ⟨?_, A, hA, rfl⟩
      obtain ⟨x, hx⟩ := hAS
      exact ⟨⟨x, (mem_inter.1 hx).2⟩, by simp [(mem_inter.1 hx).1]⟩
    · rintro ⟨⟨y, hy⟩, A, hA, rfl⟩
      exact ⟨A, ⟨hA, ⟨y, mem_inter.2 ⟨(mem_subtype.1 hy), y.2⟩⟩⟩, rfl⟩
  · have hDne : D.Nonempty := (σ.restrict S hS).nonempty_of_mem D hD
    rw [huniv]
    unfold speciesHeight
    change -∑ B ∈ restrictClusters S σ.clusters with D ⊆ B ∧ B ≠ univ,
      σ.restrictLength S B = _
    unfold SpeciesTree.restrictLength
    set s := σ.clusters.filter fun A => A ≠ univ ∧ D ⊆ A.subtype (· ∈ S) ∧
      A.subtype (· ∈ S) ≠ univ with hs
    have hinner : ∀ B ∈ (restrictClusters S σ.clusters).filter (fun B => D ⊆ B ∧ B ≠ univ),
        ∑ A ∈ σ.clusters with A ≠ univ ∧ A.subtype (· ∈ S) = B, σ.length A =
          ∑ A ∈ s with A.subtype (· ∈ S) = B, σ.length A := by
      intro B hB
      rw [mem_filter] at hB
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A
      simp only [mem_filter, hs]
      constructor
      · rintro ⟨hA, hAu, rfl⟩
        exact ⟨⟨hA, hAu, hB.2.1, hB.2.2⟩, rfl⟩
      · rintro ⟨⟨hA, hAu, -, -⟩, rfl⟩
        exact ⟨hA, hAu, rfl⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_fiberwise_of_maps_to ?_]
    · -- both sides are sums over the clusters containing `D` but not `S`
      rw [← Finset.sum_filter_add_sum_filter_not (σ.clusters.filter fun A =>
        D.map (Function.Embedding.subtype (· ∈ S)) ⊆ A ∧ A ≠ univ) (fun A => S ⊆ A)]
      have h1 : (σ.clusters.filter fun A =>
          D.map (Function.Embedding.subtype (· ∈ S)) ⊆ A ∧ A ≠ univ).filter (fun A => S ⊆ A) =
          σ.clusters.filter fun A => S ⊆ A ∧ A ≠ univ := by
        ext A
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hA, -, hAu⟩, hSA⟩
          exact ⟨hA, hSA, hAu⟩
        · rintro ⟨hA, hSA, hAu⟩
          exact ⟨⟨hA, (hmap D).trans hSA, hAu⟩, hSA⟩
      rw [h1]
      have h2 : (σ.clusters.filter fun A =>
          D.map (Function.Embedding.subtype (· ∈ S)) ⊆ A ∧ A ≠ univ).filter (fun A => ¬ S ⊆ A) =
          σ.clusters.filter fun A => A ≠ univ ∧ D ⊆ A.subtype (· ∈ S) ∧
            A.subtype (· ∈ S) ≠ univ := by
        ext A
        simp only [mem_filter, hsub, ne_eq, huniv']
        tauto
      rw [h2]
      ring
    · intro A hA
      simp only [hs, mem_filter] at hA ⊢
      refine ⟨?_, hA.2.2⟩
      unfold restrictClusters
      refine mem_image.2 ⟨A, mem_filter.2 ⟨hA.1, ?_⟩, rfl⟩
      obtain ⟨y, hy⟩ := hDne
      exact ⟨y, mem_inter.2 ⟨mem_subtype.1 (hA.2.2.1 hy), y.2⟩⟩

/-! ### Forests and lists of populations -/

section Lists

variable {Z : Type*} [DecidableEq Z]

/-- The forest of the concatenated lineages of `insert a T` is the union of the lineages of `a`
and of the concatenated lineages of `T`. -/
theorem forestObs_flatMap_insert {α : Type*} [DecidableEq α] {a : α} {T : Finset α} (ha : a ∉ T)
    (f : α → List (TimedTree Z)) :
    forestObs ((insert a T).toList.flatMap f) =
      (forestObs (f a)).union (forestObs (T.toList.flatMap f)) := by
  rw [forestObs_perm ((toList_insert ha).flatMap_right f), List.flatMap_cons, forestObs_append]

/-- Concatenating the lineages of the elements of `S` gives the forest of those of `T ⊆ S` when the
others have none. -/
theorem forestObs_flatMap_of_subset {α : Type*} [DecidableEq α] {S T : Finset α} (hTS : T ⊆ S)
    {f : α → List (TimedTree Z)} (h : ∀ a ∈ S, a ∉ T → f a = []) :
    forestObs (S.toList.flatMap f) = forestObs (T.toList.flatMap f) := by
  have hperm : S.toList.Perm (T.toList ++ (S \ T).toList) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_toList S) ?_ ?_
    · refine List.nodup_append.2 ⟨nodup_toList T, nodup_toList _, fun a ha b hb hab => ?_⟩
      subst hab
      exact (mem_sdiff.1 (mem_toList.1 hb)).2 (mem_toList.1 ha)
    · simp only [List.toFinset_append, toList_toFinset]
      exact (union_sdiff_of_subset hTS).symm
  rw [forestObs_perm (hperm.flatMap_right f), List.flatMap_append,
    List.flatMap_eq_nil_iff.2 fun a ha => h a (mem_sdiff.1 (mem_toList.1 ha)).1
      (mem_sdiff.1 (mem_toList.1 ha)).2, List.append_nil]

/-- Concatenating the lineages along the image of an injective map. -/
theorem forestObs_flatMap_image {α β : Type*} [DecidableEq α] [DecidableEq β] {T : Finset α}
    {g : α → β} (hg : Set.InjOn g T) (f : β → List (TimedTree Z)) :
    forestObs ((T.image g).toList.flatMap f) = forestObs (T.toList.flatMap fun a => f (g a)) := by
  have hperm : (T.image g).toList.Perm (T.toList.map g) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _)
      ((nodup_toList T).map_on fun a ha b hb hab => hg (mem_toList.1 ha) (mem_toList.1 hb) hab) ?_
    rw [toList_toFinset, List.toFinset_map, toList_toFinset]
  rw [forestObs_perm (hperm.flatMap_right f), List.flatMap_map]

end Lists

section Pi

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The forest of the lineages concatenated along a finite set, from forests that are measurable
functions, is measurable. -/
theorem measurable_forestObs_flatMap {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (T : Finset α) {F : α → Ω → List (TimedTree Z)}
    (hF : ∀ a ∈ T, Measurable fun x => forestObs (F a x)) :
    Measurable fun x => forestObs (T.toList.flatMap fun a => F a x) := by
  induction T using Finset.induction_on with
  | empty => simp only [toList_empty, List.flatMap_nil]; exact measurable_const
  | insert a T ha ih =>
    simp_rw [forestObs_flatMap_insert ha]
    exact measurable_forestObs_union.comp ((hF a (mem_insert_self a T)).prodMk
      (ih fun b hb => hF b (mem_insert_of_mem hb)))

/-- **Independent populations**: two families of forests indexed by a finite set `T`, each forest
depending on its own set of populations, disjoint from the sets of the others, and the two forests
of each index having the same law, have unions with the same law. -/
theorem pi_map_forestObs_flatMap {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [DecidableEq α] {N M : ℕ} (T : Finset α)
    {F : α → (ι → PopSources N) → List (TimedTree Z)}
    {G : α → (κ → PopSources M) → List (TimedTree Z)} (SF : α → Finset ι) (SG : α → Finset κ)
    (hSF : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (SF a) (SF b))
    (hSG : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (SG a) (SG b))
    (hFdep : ∀ a ∈ T, ∀ x y, (∀ i ∈ SF a, x i = y i) → F a x = F a y)
    (hGdep : ∀ a ∈ T, ∀ x y, (∀ i ∈ SG a, x i = y i) → G a x = G a y)
    (hFm : ∀ a ∈ T, Measurable fun x => forestObs (F a x))
    (hGm : ∀ a ∈ T, Measurable fun x => forestObs (G a x))
    (hlaw : ∀ a ∈ T, (Measure.pi fun _ : ι => popLaw N).map (fun x => forestObs (F a x)) =
      (Measure.pi fun _ : κ => popLaw M).map (fun x => forestObs (G a x))) :
    (Measure.pi fun _ : ι => popLaw N).map (fun x => forestObs (T.toList.flatMap fun a => F a x)) =
      (Measure.pi fun _ : κ => popLaw M).map
        (fun x => forestObs (T.toList.flatMap fun a => G a x)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [toList_empty, List.flatMap_nil, Measure.map_const, measure_univ, one_smul]
  | insert a T ha ih =>
    have hsub : ∀ b ∈ T, b ∈ insert a T := fun b hb => mem_insert_of_mem hb
    have ha' : a ∈ insert a T := mem_insert_self a T
    simp_rw [forestObs_flatMap_insert ha]
    -- the forest of `a` and those of `T` depend on disjoint sets of populations
    have hdF : Disjoint (SF a) (T.biUnion SF) := by
      rw [disjoint_biUnion_right]
      exact fun b hb => hSF a ha' b (hsub b hb) fun h => ha (h ▸ hb)
    have hdG : Disjoint (SG a) (T.biUnion SG) := by
      rw [disjoint_biUnion_right]
      exact fun b hb => hSG a ha' b (hsub b hb) fun h => ha (h ▸ hb)
    rw [pi_map_union (hFm a ha') (measurable_forestObs_flatMap T fun b hb => hFm b (hsub b hb))
        hdF (fun x y h => by rw [hFdep a ha' x y h])
        (fun x y h => by
          congr 1
          refine List.flatMap_congr fun b hb => hFdep b (hsub b (mem_toList.1 hb)) x y
            fun i hi => h i (mem_biUnion.2 ⟨b, mem_toList.1 hb, hi⟩)),
      pi_map_union (hGm a ha') (measurable_forestObs_flatMap T fun b hb => hGm b (hsub b hb))
        hdG (fun x y h => by rw [hGdep a ha' x y h])
        (fun x y h => by
          congr 1
          refine List.flatMap_congr fun b hb => hGdep b (hsub b (mem_toList.1 hb)) x y
            fun i hi => h i (mem_biUnion.2 ⟨b, mem_toList.1 hb, hi⟩)),
      hlaw a ha',
      ih (fun b hb c hc => hSF b (hsub b hb) c (hsub c hc))
        (fun b hb c hc => hSG b (hsub b hb) c (hsub c hc))
        (fun b hb => hFdep b (hsub b hb)) (fun b hb => hGdep b (hsub b hb))
        (fun b hb => hFm b (hsub b hb)) (fun b hb => hGm b (hsub b hb))
        (fun b hb => hlaw b (hsub b hb))]

end Pi

/-! ### The laws of the forests leaving the populations -/

/-- The law of the forest that the lineages leaving the population of the cluster `A` of `σ`
induce on the taxa labelled by `g`, heights measured from `c`, under independent sources for the
populations. -/
def restrictedForestLaw (σ : SpeciesTree X) (g : X → Option Y) (c : ℝ) (A : Finset X) :
    Measure (ForestObs Y) :=
  (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map fun η =>
    forestObs (restrictLineages g c (mscLineages σ (ofPopSources η) A))

/-- The law of the forest of the lineages entering the population of the cluster `D` of `τ`,
under independent sources for the populations. -/
def enteringForestLaw (τ : SpeciesTree Y) (D : Finset Y) : Measure (ForestObs Y) :=
  (Measure.pi fun _ : Finset Y => popLaw (Fintype.card Y)).map fun η =>
    forestObs (enteringLineages τ (ofPopSources η) D)

/-- The population of a cluster starts below its top. -/
theorem coe_sub_le_shiftTop_populationTop (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ σ.clusters) (c : ℝ) :
    ((speciesHeight σ A - c : ℝ) : WithTop ℝ) ≤ shiftTop (populationTop σ A) c := by
  unfold populationTop
  split_ifs with h
  · exact le_top
  · rw [shiftTop_coe, WithTop.coe_le_coe]
    linarith [σ.length_pos A hA h]

/-- **The population of a cluster**: the forest leaving it is the forest entering it, run through
Kingman's coalescent from its node to its top. -/
theorem map_forestObs_mscLineages (τ : SpeciesTree Y) {D : Finset Y} (hD : D ∈ τ.clusters) :
    (Measure.pi fun _ : Finset Y => popLaw (Fintype.card Y)).map
        (fun η => forestObs (mscLineages τ (ofPopSources η) D)) =
      (enteringForestLaw τ D).bind (kingmanLaw (speciesHeight τ D) (populationTop τ D)) := by
  have : Nonempty Y := ⟨(τ.nonempty_of_mem D hD).choose⟩
  simp_rw [mscLineages_eq_popRun, popSources_ofPopSources]
  refine pi_map_forestObs_popRun D (goodForest_mscLineages τ _ rfl hD).1
    (fun η d => enteringLineages_congr τ fun B _ hBD => ?_)
    (fun η => validForest_enteringLineages τ _ hD)
    (fun η => (validForest_enteringLineages τ _ hD).length_le.trans (Nat.le_succ _)) _ _
  simp only [popSources_ofPopSources]
  exact Function.update_of_ne (ne_of_lt hBD) _ _

/-- The lineages entering the population of a leaf. -/
theorem enteringLineages_singleton (τ : SpeciesTree Y) (ω : MSCSources Y) (y : Y) :
    enteringLineages τ ω {y} = [TimedTree.leaf y (speciesHeight τ {y})] := by
  simp [enteringLineages, τ.isHierarchy.childClusters_singleton y]

/-! ### The induction on the clusters of the species tree -/

section Induction

variable {σ : SpeciesTree X} {τ : SpeciesTree Y} {e : Y ↪ X}

/-- The trace on `e` of a cluster of `σ` with a nonempty trace is a cluster of `τ`. -/
theorem SpeciesTree.IsInducedAlong.preimage_mem (hτ : τ.IsInducedAlong σ e) {A : Finset X}
    (hA : A ∈ σ.clusters) (hne : (A.preimage e e.injective.injOn).Nonempty) :
    A.preimage e e.injective.injOn ∈ τ.clusters :=
  (hτ.mem_clusters _).2 ⟨hne, A, hA, rfl⟩

/-- The trace of a child of a cluster `A` with a nonempty trace that does not contain all the
traced taxa of `A` is a maximal proper subcluster of the trace of `A`. -/
theorem SpeciesTree.IsInducedAlong.maximal (hτ : τ.IsInducedAlong σ e) {A B : Finset X}
    (hA : A ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters A)
    (hBne : (B.preimage e e.injective.injOn).Nonempty)
    (hBA : B.preimage e e.injective.injOn ≠ A.preimage e e.injective.injOn)
    {D' : Finset Y} (hD' : D' ∈ τ.clusters) :
    ¬ (B.preimage e e.injective.injOn ⊂ D' ∧ D' ⊂ A.preimage e e.injective.injOn) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hD'ne, A', hA', rfl⟩ := (hτ.mem_clusters D').1 hD'
  obtain ⟨i, hi⟩ := hD'ne
  have hiA' : e i ∈ A' := Finset.mem_preimage.1 hi
  have hiA : e i ∈ A := Finset.mem_preimage.1 (h2.subset hi)
  rcases σ.isHierarchy.subset_or_subset_of_mem hA' hA hiA' hiA with hsub | hsub
  · -- `A' ⊂ A`: it lies in a child of `A`
    have hne : A' ≠ A := by
      rintro rfl
      exact (ne_of_lt h2) rfl
    obtain ⟨B', hB', hA'B'⟩ := σ.isHierarchy.exists_mem_childClusters_superset hA'
      (ssubset_of_subset_of_ne hsub hne)
    have hD'B' : A'.preimage e e.injective.injOn ⊆ B'.preimage e e.injective.injOn :=
      Finset.monotone_preimage e.injective hA'B'
    obtain ⟨j, hj⟩ := hBne
    by_cases hBB' : B = B'
    · subst hBB'
      exact absurd (h1.trans_le hD'B') (lt_irrefl _)
    · exact Finset.disjoint_left.1 (Finset.disjoint_preimage
        (σ.isHierarchy.disjoint_of_mem_childClusters hB hB' hBB')) hj (hD'B' (h1.subset hj))
  · -- `A ⊆ A'`: then the trace of `A` is in that of `A'`
    exact absurd (h2.trans_le (Finset.monotone_preimage e.injective hsub)) (lt_irrefl _)

/-- **The forest of the marked lineages leaving the population of a cluster.** Mark the taxa
`e(Y)` and measure the heights from their most recent common ancestor in `σ`. The marked lineages
leaving the population of a cluster `A` of `σ` form the forest entering the population of the
trace `D` of `A` in `τ`, run through Kingman's coalescent from the node of `D` to the top of the
population of `A`; they form the empty forest when `D` is empty. -/
theorem restrictedForestLaw_eq (hτ : τ.IsInducedAlong σ e) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      restrictedForestLaw σ (Function.partialInv e) (speciesHeight σ (univ.map e)) A =
        if (A.preimage e e.injective.injOn).Nonempty then
          (enteringForestLaw τ (A.preimage e e.injective.injOn)).bind
            (kingmanLaw (speciesHeight τ (A.preimage e e.injective.injOn))
              (shiftTop (populationTop σ A) (speciesHeight σ (univ.map e))))
        else Measure.dirac (forestObs []) := by
  set g := Function.partialInv e with hg_def
  set c := speciesHeight σ (univ.map e) with hc
  have hgi : ∀ x y, g x = some y ↔ e y = x := fun x y => e.injective.isPartialInv y x
  have hg : ∀ x x' y, g x = some y → g x' = some y → x = x' := fun x x' y hx hx' =>
    ((hgi x y).1 hx).symm.trans ((hgi x' y).1 hx')
  have hY : Nonempty Y := ⟨(τ.nonempty_of_mem univ τ.univ_mem).choose⟩
  have hX : Nonempty X := ⟨e (Classical.arbitrary Y)⟩
  have hfor : ∀ (o : ForestObs Y), o.Realizable → o.1.1.card ≤ 1 → ∀ t top,
      kingmanLaw t top o = Measure.dirac o :=
    fun o ho h t top => kingmanLaw_of_card_le_one ho h t top
  have hempty : (forestObs ([] : List (TimedTree Y))).Realizable := ⟨[], List.nodup_nil, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  set μ := Measure.pi fun _ : Finset X => popLaw (Fintype.card X) with hμ
  by_cases h1 : A.card = 1
  · -- a leaf
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    have hout : ∀ ω : MSCSources X, mscLineages σ ω {x} =
        [TimedTree.leaf x (speciesHeight σ {x})] := by
      intro ω
      rw [mscLineages_eq_popRun]
      have hent : enteringLineages σ ω {x} = [TimedTree.leaf x (speciesHeight σ {x})] := by
        simp [enteringLineages, σ.isHierarchy.childClusters_singleton x]
      rw [hent, popRun_of_length_le_one _ _ (by simp)]
    unfold restrictedForestLaw
    simp_rw [hout]
    rw [Measure.map_const, measure_univ, one_smul]
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      have htr : ({e y} : Finset X).preimage e e.injective.injOn = {y} := by
        ext z
        simp [e.injective.eq_iff]
      have hy : {y} ∈ τ.clusters := τ.singleton_mem y
      rw [htr, ite_eq_left (singleton_nonempty y)]
      have hent : enteringForestLaw τ {y} =
          Measure.dirac (forestObs [TimedTree.leaf y (speciesHeight τ {y})]) := by
        unfold enteringForestLaw
        simp_rw [enteringLineages_singleton]
        rw [Measure.map_const, measure_univ, one_smul]
      have hleaf : (forestObs [TimedTree.leaf y (speciesHeight τ {y})]).Realizable :=
        ⟨_, by simp [ValidForest, lineageTaxa, GeneTree.leaves], rfl⟩
      rw [hent, Measure.dirac_bind (measurable_kingmanLaw _ _), hfor _ hleaf (by simp [forestObs])]
      congr 1
      have hR : restrictLineage g c (TimedTree.leaf (e y) (speciesHeight σ {e y})) =
          some (TimedTree.leaf y (speciesHeight τ {y})) := by
        show (g (e y)).map _ = _
        rw [(hgi (e y) y).2 rfl, hτ.speciesHeight_eq {y} hy, map_singleton]
        rfl
      simp only [restrictLineages, List.filterMap_cons, List.filterMap_nil, hR]
    · simp only [not_exists] at hx
      have htr : ({x} : Finset X).preimage e e.injective.injOn = ∅ := by
        ext z
        simp [hx z]
      rw [htr, ite_eq_right (by simp)]
      congr 1
      have hR : restrictLineage g c (TimedTree.leaf x (speciesHeight σ {x})) = none := by
        show (g x).map _ = _
        rcases hgx : g x with _ | y
        · rfl
        · exact absurd ((hgi x y).1 hgx) (hx y)
      simp only [restrictLineages, List.filterMap_cons, List.filterMap_nil, hR]
  · -- a cluster with at least two taxa
    have h2 : 2 ≤ A.card := by
      have := (σ.nonempty_of_mem A hA).card_pos
      omega
    set cs := childClusters σ.clusters A with hcs
    set tr : Finset X → Finset Y := fun B => B.preimage e e.injective.injOn with htr_def
    have hstep : restrictedForestLaw σ g c A = (μ.map fun η => forestObs (restrictLineages g c
        (enteringLineages σ (ofPopSources η) A))).bind
        (kingmanLaw (speciesHeight σ A - c) (shiftTop (populationTop σ A) c)) := by
      unfold restrictedForestLaw
      simp_rw [mscLineages_eq_popRun σ _ A, popSources_ofPopSources]
      refine pi_map_forestObs_restrictLineages_popRun A (goodForest_mscLineages σ _ rfl hA).1
        (fun η d => enteringLineages_congr σ fun B _ hBA => ?_)
        (fun η => validForest_enteringLineages σ _ hA)
        (fun η => (validForest_enteringLineages σ _ hA).length_le.trans (Nat.le_succ _)) hg c _ _
      simp only [popSources_ofPopSources]
      exact Function.update_of_ne (ne_of_lt hBA) _ _
    have hent : ∀ ω, restrictLineages g c (enteringLineages σ ω A) =
        cs.toList.flatMap fun B => restrictLineages g c (mscLineages σ ω B) := by
      intro ω
      rw [enteringLineages, ite_eq_right (by omega), List.nil_append, restrictLineages,
        List.filterMap_flatMap]
      rfl
    have hnil : ∀ ω, ∀ B ∈ cs, tr B = ∅ →
        restrictLineages g c (mscLineages σ ω B) = [] := by
      intro ω B hB h
      refine restrictLineages_mscLineages_eq_nil c σ ω (mem_childClusters.1 hB).1 fun x hx => ?_
      rcases hgx : g x with _ | y
      · rfl
      · have : y ∈ tr B := Finset.mem_preimage.2 (((hgi x y).1 hgx) ▸ hx)
        rw [h] at this
        exact absurd this (notMem_empty y)
    set NE := cs.filter fun B => (tr B).Nonempty with hNE
    have hNEcs : NE ⊆ cs := filter_subset _ _
    have hentNE : ∀ η, forestObs (restrictLineages g c (enteringLineages σ (ofPopSources η) A)) =
        forestObs (NE.toList.flatMap fun B =>
          restrictLineages g c (mscLineages σ (ofPopSources η) B)) := by
      intro η
      rw [hent]
      refine forestObs_flatMap_of_subset hNEcs fun B hB hBNE => hnil _ B hB ?_
      by_contra h
      exact hBNE (mem_filter.2 ⟨hB, nonempty_of_ne_empty h⟩)
    have htrA : tr A = NE.biUnion tr := by
      ext i
      constructor
      · intro hi
        have hiA : e i ∈ A := Finset.mem_preimage.1 hi
        obtain ⟨B, hB, hiB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hiA
        have hiB' : i ∈ tr B := Finset.mem_preimage.2 hiB
        exact mem_biUnion.2 ⟨B, mem_filter.2 ⟨hB, ⟨i, hiB'⟩⟩, hiB'⟩
      · intro hi
        obtain ⟨B, hB, hiB⟩ := mem_biUnion.1 hi
        exact Finset.monotone_preimage e.injective
          (mem_childClusters.1 (hNEcs hB)).2.1.subset hiB
    have hdisj : ∀ B ∈ cs, ∀ B' ∈ cs, B ≠ B' → Disjoint (tr B) (tr B') :=
      fun B hB B' hB' h => Finset.disjoint_preimage
        (σ.isHierarchy.disjoint_of_mem_childClusters hB hB' h)
    -- the law of a marked forest leaving a child of `A` with marked taxa, at the node of `A`
    have hIH : ∀ B ∈ NE, restrictedForestLaw σ g c B = (enteringForestLaw τ (tr B)).bind
        (kingmanLaw (speciesHeight τ (tr B)) ((speciesHeight σ A - c : ℝ) : WithTop ℝ)) := by
      intro B hB
      have hBc := mem_childClusters.1 (hNEcs hB)
      rw [ih B.card (hn ▸ Finset.card_lt_card hBc.2.1) rfl hBc.1,
        ite_eq_left (mem_filter.1 hB).2, populationTop_of_mem_childClusters σ hA (hNEcs hB),
        shiftTop_coe]
    have hmR : ∀ B ∈ cs, Measurable fun η : Finset X → PopSources (Fintype.card X) =>
        forestObs (restrictLineages g c (mscLineages σ (ofPopSources η) B)) :=
      fun B hB => GoodForest.measurable_forestObs_restrictLineages
        (goodForest_mscLineages σ _ rfl (mem_childClusters.1 hB).1).2 _ c
    rw [hstep, show A.preimage e e.injective.injOn = tr A from rfl]
    by_cases hNE0 : NE = ∅
    · -- no marked taxon below `A`
      have hR : ∀ η, forestObs (restrictLineages g c
          (enteringLineages σ (ofPopSources η) A)) = forestObs [] := by
        intro η
        rw [hentNE, hNE0, toList_empty, List.flatMap_nil]
      simp_rw [hR]
      rw [htrA, hNE0, biUnion_empty, ite_eq_right (by simp), Measure.map_const, measure_univ,
        one_smul, Measure.dirac_bind (measurable_kingmanLaw _ _),
        hfor _ hempty (by simp [forestObs])]
    by_cases hNE1 : NE.card = 1
    · -- the marked taxa below `A` come from a single child
      obtain ⟨B, hNEB⟩ := Finset.card_eq_one.1 hNE1
      have hB : B ∈ NE := hNEB ▸ mem_singleton_self B
      have hBcs := (mem_filter.1 hB).1
      have hBne := (mem_filter.1 hB).2
      have htr : tr A = tr B := by rw [htrA, hNEB, singleton_biUnion]
      have hD : tr B ∈ τ.clusters := hτ.preimage_mem (mem_childClusters.1 hBcs).1 hBne
      have hlaw : (μ.map fun η => forestObs (restrictLineages g c
          (enteringLineages σ (ofPopSources η) A))) = restrictedForestLaw σ g c B := by
        unfold restrictedForestLaw
        congr 1
        funext η
        rw [hentNE, hNEB, toList_singleton, List.flatMap_singleton]
      rw [hlaw, hIH B hB, htr, ite_eq_left hBne,
        Measure.bind_bind (measurable_kingmanLaw _ _).aemeasurable
          (measurable_kingmanLaw _ _).aemeasurable]
      congr 1
      funext o
      refine kingmanLaw_bind_kingmanLaw o ?_ (coe_sub_le_shiftTop_populationTop σ hA c)
      rw [hτ.speciesHeight_eq _ hD, sub_le_sub_iff_right]
      refine speciesHeight_mono σ (Finset.map_subset_iff_subset_preimage.2 subset_rfl |>.trans ?_)
      exact (mem_childClusters.1 hBcs).2.1.subset
    · -- the marked taxa below `A` come from several children: a node of `τ`
      have hNE2 : 1 < NE.card := by
        have := Finset.card_pos.2 (nonempty_of_ne_empty hNE0)
        omega
      obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := Finset.one_lt_card.1 hNE2
      have hother : ∀ B, ∃ B' ∈ NE, B' ≠ B := by
        intro B
        by_cases h : B₁ = B
        · exact ⟨B₂, hB₂, fun e => hB₁₂ (h.trans e.symm)⟩
        · exact ⟨B₁, hB₁, h⟩
      have hDne : (tr A).Nonempty := by
        rw [htrA]
        obtain ⟨i, hi⟩ := (mem_filter.1 hB₁).2
        exact ⟨i, mem_biUnion.2 ⟨B₁, hB₁, hi⟩⟩
      have hDS : tr A ∈ τ.clusters := hτ.preimage_mem hA hDne
      -- the children of the node `tr A` of `τ` are the traces of the children in `NE`
      have hchild_of : ∀ B ∈ NE, tr B ∈ childClusters τ.clusters (tr A) := by
        intro B hB
        have hBcs := (mem_filter.1 hB).1
        have hBne := (mem_filter.1 hB).2
        have hsub : tr B ⊆ tr A :=
          Finset.monotone_preimage e.injective (mem_childClusters.1 hBcs).2.1.subset
        have hne : tr B ≠ tr A := by
          intro h
          obtain ⟨B', hB', hBB'⟩ := hother B
          obtain ⟨i, hi⟩ := (mem_filter.1 hB').2
          have hiD : i ∈ tr A := Finset.monotone_preimage e.injective
            (mem_childClusters.1 (hNEcs hB')).2.1.subset hi
          rw [← h] at hiD
          exact Finset.disjoint_left.1 (hdisj B' (hNEcs hB') B hBcs hBB') hi hiD
        refine mem_childClusters.2 ⟨hτ.preimage_mem (mem_childClusters.1 hBcs).1 hBne,
          ssubset_of_subset_of_ne hsub hne, fun D' hD' h1 h2 => ?_⟩
        exact hτ.maximal hA hBcs hBne hne hD' ⟨h1, h2⟩
      have hinj : Set.InjOn tr NE := by
        intro B hB B' hB' h
        by_contra hBB'
        obtain ⟨i, hi⟩ := (mem_filter.1 (mem_coe.1 hB)).2
        have hi' : i ∈ tr B' := (h : tr B = tr B') ▸ hi
        exact Finset.disjoint_left.1 (hdisj B (hNEcs hB) B' (hNEcs hB') hBB') hi hi'
      have hchild : childClusters τ.clusters (tr A) = NE.image tr := by
        ext D'
        constructor
        · intro hD'
          obtain ⟨i, hi⟩ := τ.nonempty_of_mem D' (mem_childClusters.1 hD').1
          have hiD : i ∈ tr A := (mem_childClusters.1 hD').2.1.subset hi
          obtain ⟨B, hB, hiB⟩ := mem_biUnion.1 (htrA ▸ hiD)
          refine mem_image.2 ⟨B, hB, ?_⟩
          by_contra hne
          exact Finset.disjoint_left.1 (τ.isHierarchy.disjoint_of_mem_childClusters
            (hchild_of B hB) hD' hne) hiB hi
        · intro hD'
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hD'
          exact hchild_of B hB
      -- the height of the node `tr A` is the height of `A`
      have hheight : speciesHeight τ (tr A) = speciesHeight σ A - c := by
        rw [hτ.speciesHeight_eq _ hDS]
        congr 1
        refine speciesHeight_eq_of_forall_subset σ
          (Finset.map_subset_iff_subset_preimage.2 subset_rfl) fun C hC hDC => ?_
        obtain ⟨i, hi⟩ := (mem_filter.1 hB₁).2
        have hiD : i ∈ tr A := htrA ▸ mem_biUnion.2 ⟨B₁, hB₁, hi⟩
        have hiC : e i ∈ C := hDC (mem_map_of_mem e hiD)
        have hiA : e i ∈ A := Finset.mem_preimage.1 hiD
        rcases σ.isHierarchy.subset_or_subset_of_mem hC hA hiC hiA with hCA | hAC
        · by_contra hAC
          have hCA' : C ⊂ A := ssubset_of_subset_of_ne hCA fun h => hAC (h ▸ subset_rfl)
          obtain ⟨B, hB, hCB⟩ := σ.isHierarchy.exists_mem_childClusters_superset hC hCA'
          have hDB : tr A ⊆ tr B := fun j hj => Finset.mem_preimage.2
            (hCB (hDC (mem_map_of_mem e hj)))
          obtain ⟨B', hB', hBB'⟩ := hother B
          obtain ⟨j, hj⟩ := (mem_filter.1 hB').2
          have hjD : j ∈ tr A := Finset.monotone_preimage e.injective
            (mem_childClusters.1 (hNEcs hB')).2.1.subset hj
          exact Finset.disjoint_left.1 (hdisj B' (hNEcs hB') B hB hBB') hj (hDB hjD)
        · exact hAC
      -- the marked forest entering the population of `A` has the law of the forest entering
      -- the population of `tr A`
      have hlaw : (μ.map fun η => forestObs (restrictLineages g c
          (enteringLineages σ (ofPopSources η) A))) = enteringForestLaw τ (tr A) := by
        have hDcard : (tr A).card ≠ 1 := by
          intro h
          obtain ⟨i, hi⟩ := (mem_filter.1 hB₁).2
          obtain ⟨j, hj⟩ := (mem_filter.1 hB₂).2
          have hi' : i ∈ tr A := htrA ▸ mem_biUnion.2 ⟨B₁, hB₁, hi⟩
          have hj' : j ∈ tr A := htrA ▸ mem_biUnion.2 ⟨B₂, hB₂, hj⟩
          have hij : i = j := Finset.card_le_one.1 h.le i hi' j hj'
          subst hij
          exact Finset.disjoint_left.1 (hdisj B₁ (hNEcs hB₁) B₂ (hNEcs hB₂) hB₁₂) hi hj
        have hτent : ∀ η : Finset Y → PopSources (Fintype.card Y),
            forestObs (enteringLineages τ (ofPopSources η) (tr A)) =
              forestObs (NE.toList.flatMap fun B => mscLineages τ (ofPopSources η) (tr B)) := by
          intro η
          rw [enteringLineages, ite_eq_right hDcard, List.nil_append, hchild,
            forestObs_flatMap_image hinj]
        unfold enteringForestLaw
        simp_rw [hentNE, hτent]
        refine pi_map_forestObs_flatMap NE (fun B => σ.clusters.filter (· ⊆ B))
          (fun B => τ.clusters.filter (· ⊆ tr B)) ?_ ?_ ?_ ?_ (fun B hB => hmR B (hNEcs hB))
          (fun B hB => GoodForest.measurable_forestObs
            (goodForest_mscLineages τ _ rfl (mem_childClusters.1 (hchild_of B hB)).1).2) ?_
        · intro B hB B' hB' hBB'
          rw [Finset.disjoint_left]
          intro C hC hC'
          obtain ⟨y, hy⟩ := σ.nonempty_of_mem C (mem_filter.1 hC).1
          exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters (hNEcs hB)
            (hNEcs hB') hBB') ((mem_filter.1 hC).2 hy) ((mem_filter.1 hC').2 hy)
        · intro B hB B' hB' hBB'
          rw [Finset.disjoint_left]
          intro C hC hC'
          obtain ⟨y, hy⟩ := τ.nonempty_of_mem C (mem_filter.1 hC).1
          exact Finset.disjoint_left.1 (hdisj B (hNEcs hB) B' (hNEcs hB') hBB')
            ((mem_filter.1 hC).2 hy) ((mem_filter.1 hC').2 hy)
        · intro B hB x y h
          rw [(mscLineages_congr σ (ω := ofPopSources x) (ω' := ofPopSources y) _ rfl
            (mem_childClusters.1 (hNEcs hB)).1 fun C hC hCB => by
              simp only [popSources_ofPopSources]
              exact h C (mem_filter.2 ⟨hC, hCB⟩)).2]
        · intro B hB x y h
          rw [(mscLineages_congr τ (ω := ofPopSources x) (ω' := ofPopSources y) _ rfl
            (mem_childClusters.1 (hchild_of B hB)).1 fun C hC hCB => by
              simp only [popSources_ofPopSources]
              exact h C (mem_filter.2 ⟨hC, hCB⟩)).2]
        · intro B hB
          have hBD := hchild_of B hB
          change restrictedForestLaw σ g c B = _
          rw [hIH B hB, map_forestObs_mscLineages τ (mem_childClusters.1 hBD).1,
            populationTop_of_mem_childClusters τ hDS hBD, hheight]
      rw [hlaw, ite_eq_left hDne, hheight]

end Induction

/-! ### The gene tree -/

/-- Above the root of the species tree, the lineages of all the taxa coalesce into one. -/
theorem mscLineages_univ_eq_singleton (σ : SpeciesTree X) (ω : MSCSources X) :
    ∃ T, mscLineages σ ω univ = [T] := by
  have hne : enteringLineages σ ω univ ≠ [] := by
    intro h
    have := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).1
    rw [h] at this
    obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
    have hx := mem_toList.2 (mem_univ x)
    exact List.not_mem_nil (this.mem_iff.2 hx)
  have h1 : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq_popRun, populationTop, ite_eq_left rfl]
    exact length_popRun_top _ hne _
  match e : mscLineages σ ω univ, h1 with
  | [T], _ => exact ⟨T, rfl⟩

/-- The profile of the gene tree, from the forest leaving the root population. -/
theorem profile_mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) :
    (mscGeneTree σ ω).profile = toProfile (forestObs (mscLineages σ ω univ)) := by
  obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
  rw [mscGeneTree, hT, profile_eq_toProfile]
  rfl

omit [Fintype Y] in
/-- The profile of the gene tree induced along `e`, heights measured from `c`, from the forest of
the marked lineages leaving the root population. -/
theorem profile_induceAlong_mscGeneTree [Nonempty Y] (σ : SpeciesTree X) (e : Y ↪ X) (c : ℝ)
    (ω : MSCSources X) :
    (((mscGeneTree σ ω).induceAlong e).lower c).profile =
      toProfile (forestObs (restrictLineages (Function.partialInv e) c
        (mscLineages σ ω univ))) := by
  obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
  have hgene : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  -- the lineage carries a taxon `e y`, which is marked
  obtain ⟨R, hR⟩ : ∃ R, T.induce (Function.partialInv e) = some R := by
    rcases h : T.induce (Function.partialInv e) with _ | R
    · have hl := TimedTree.leaves_induceAux (Function.partialInv e) T.height T.tree
      change (T.induce (Function.partialInv e)).elim [] _ = _ at hl
      rw [h] at hl
      set y := Classical.arbitrary Y
      have hmem : e y ∈ T.tree.leaves := by
        have := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).2
        rw [hT] at this
        have h0 := this.mem_iff.2 (mem_toList.2 (mem_univ (e y)))
        simpa [lineageTaxa] using h0
      have : y ∈ T.tree.leaves.filterMap (Function.partialInv e) :=
        List.mem_filterMap.2 ⟨e y, hmem, Function.partialInv_left e.injective y⟩
      rw [← hl] at this
      exact absurd this List.not_mem_nil
    · exact ⟨R, rfl⟩
  have hres : restrictLineage (Function.partialInv e) c T = some (R.lower c) := by
    rw [restrictLineage, TimedTree.induce_lower, hR]
    rfl
  rw [hgene, TimedTree.induceAlong, hR, Option.getD_some, hT, restrictLineages,
    List.filterMap_cons, hres, List.filterMap_nil, profile_eq_toProfile]

/-- **Marginalization of the multispecies coalescent with coalescence times**. Let `τ` be the
species tree that `σ` induces along the embedding `e : Y ↪ X`. Under the multispecies coalescent of
Rannala and Yang (2003) on `σ`, the gene tree induced along `e`, with its heights measured from
the most recent common ancestor of `e(Y)` in `σ`, has the law of the gene tree of the multispecies
coalescent on `τ`: their clusters and the heights of their clusters are identically
distributed. -/
theorem SpeciesTree.IsInducedAlong.identDistrib_profile [Nonempty Y] {τ : SpeciesTree Y}
    {σ : SpeciesTree X} {e : Y ↪ X} (hτ : τ.IsInducedAlong σ e) :
    IdentDistrib
      (fun ω => (((mscGeneTree σ ω).induceAlong e).lower (speciesHeight σ (univ.map e))).profile)
      (fun ω => (mscGeneTree τ ω).profile) (mscSourcesLaw X) (mscSourcesLaw Y) := by
  set c := speciesHeight σ (univ.map e) with hc
  set g := Function.partialInv e with hg
  have hF : (fun ω => (((mscGeneTree σ ω).induceAlong e).lower c).profile) =
      (fun η => toProfile (forestObs (restrictLineages g c
        (mscLineages σ (ofPopSources η) univ)))) ∘ fun ω A => popSources ω A := by
    funext ω
    rw [Function.comp_apply, profile_induceAlong_mscGeneTree, ofPopSources_popSources]
  have hG : (fun ω => (mscGeneTree τ ω).profile) =
      (fun η => toProfile (forestObs (mscLineages τ (ofPopSources η) univ))) ∘
        fun ω A => popSources ω A := by
    funext ω
    rw [Function.comp_apply, profile_mscGeneTree, ofPopSources_popSources]
  have hFm : Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      forestObs (restrictLineages g c (mscLineages σ (ofPopSources η) univ)) :=
    GoodForest.measurable_forestObs_restrictLineages
      (goodForest_mscLineages σ _ rfl σ.univ_mem).2 _ c
  have hGm : Measurable fun η : Finset Y → PopSources (Fintype.card Y) =>
      forestObs (mscLineages τ (ofPopSources η) univ) :=
    GoodForest.measurable_forestObs (goodForest_mscLineages τ _ rfl τ.univ_mem).2
  have hFp : Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      toProfile (forestObs (restrictLineages g c (mscLineages σ (ofPopSources η) univ))) :=
    measurable_toProfile.comp hFm
  have hGp : Measurable fun η : Finset Y → PopSources (Fintype.card Y) =>
      toProfile (forestObs (mscLineages τ (ofPopSources η) univ)) :=
    measurable_toProfile.comp hGm
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact (hFp.comp measurePreserving_popSources.measurable).aemeasurable
  · rw [hG]
    exact (hGp.comp measurePreserving_popSources.measurable).aemeasurable
  · rw [hF, hG, ← Measure.map_map hFp measurePreserving_popSources.measurable,
      ← Measure.map_map hGp measurePreserving_popSources.measurable,
      measurePreserving_popSources.map_eq, measurePreserving_popSources.map_eq]
    have e1 : (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map
        (fun η => toProfile (forestObs (restrictLineages g c
          (mscLineages σ (ofPopSources η) univ)))) =
        ((Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map fun η =>
          forestObs (restrictLineages g c (mscLineages σ (ofPopSources η) univ))).map toProfile :=
      (Measure.map_map measurable_toProfile hFm).symm
    have e2 : (Measure.pi fun _ : Finset Y => popLaw (Fintype.card Y)).map
        (fun η => toProfile (forestObs (mscLineages τ (ofPopSources η) univ))) =
        ((Measure.pi fun _ : Finset Y => popLaw (Fintype.card Y)).map fun η =>
          forestObs (mscLineages τ (ofPopSources η) univ)).map toProfile :=
      (Measure.map_map measurable_toProfile hGm).symm
    rw [e1, e2]
    congr 1
    have h := restrictedForestLaw_eq hτ _ rfl σ.univ_mem
    have huniv : (univ : Finset X).preimage e e.injective.injOn = univ :=
      Finset.preimage_univ _
    rw [huniv, ite_eq_left univ_nonempty] at h
    change restrictedForestLaw σ g c univ = _
    rw [h, map_forestObs_mscLineages τ τ.univ_mem]
    simp [populationTop, shiftTop]

/-- **Marginalization of the multispecies coalescent with coalescence times to a set of taxa**:
under the multispecies coalescent on `σ`, the gene tree induced on a nonempty set `S` of taxa,
with its heights measured from the most recent common ancestor of `S` in `σ`, has the law of the
gene tree of the multispecies coalescent on the induced species tree `σ(S)`. The timed form of
`SpeciesTree.rootedDist_restrict`. -/
theorem SpeciesTree.identDistrib_profile_restrict (σ : SpeciesTree X) (S : Finset X)
    (hS : S.Nonempty) :
    haveI : Nonempty S := hS.to_subtype
    IdentDistrib
      (fun ω => (((mscGeneTree σ ω).induceAlong (Function.Embedding.subtype (· ∈ S))).lower
        (speciesHeight σ S)).profile)
      (fun ω => (mscGeneTree (σ.restrict S hS) ω).profile) (mscSourcesLaw X)
      (mscSourcesLaw S) := by
  have : Nonempty S := hS.to_subtype
  have h := (σ.restrict_isInducedAlong S hS).identDistrib_profile
  rwa [univ_eq_attach, attach_map_val] at h

end Phylogenetics
