module

public import Phylogenetics.Coalescent.Times.Sources
public import Phylogenetics.ForMathlib.Probability.Distributions.Exponential
public import Phylogenetics.Hierarchy.SpeciesTree

/-!
# The multispecies coalescent with coalescence times

The gene tree of one gene under the multispecies coalescent on a rooted species tree, with the
heights of its nodes in coalescent units: Rannala and Yang (2003). The species tree is
`Phylogenetics.SpeciesTree X`, a hierarchy of clusters on a finite set `X` of taxa with a positive
length in coalescent units on the branch above each cluster other than the root; one lineage is
sampled per taxon. Its nodes need not be at the same height. `speciesHeight σ S` is the height of
the most recent common ancestor of `S` in `σ`, with the root at height `0`: minus the total length
of the branches above the clusters that contain `S`. The population of a cluster `A` is the branch
above its node, from `speciesHeight σ A` to the node of its parent (`populationTop σ A`, `⊤` for
the root, whose population lasts forever).

In each population, while `n ≥ 2` lineages are present, the waiting time to the next coalescence
is exponential with rate `C(n, 2)` and the two lineages that coalesce are a uniformly chosen pair,
independent of the waiting time: Kingman's coalescent (Kingman 1982). The waiting times and the
pairs are read from independent random sources, one fresh source for each population and each
number of lineages in it.

[J. F. C. Kingman, *The coalescent*, Stochastic Process. Appl. 13 (1982) 235–248]

[B. Rannala, Z. Yang, *Bayes estimation of species divergence times and ancestral population sizes
using DNA sequences from multiple loci*, Genetics 164 (2003) 1645–1656]

* `MSCSources X`: for each set `A` of taxa (a population when `A` is a cluster of the species tree;
  the other sets are not used) and each number `k + 2` of lineages (`k : Fin (card X)`), a waiting
  time and the index of the coalescing pair among the `C(k + 2, 2)` pairs. `mscSourcesLaw X`:
  their law, the product of exponential laws of rates `C(k + 2, 2)` and of uniform laws on the
  pairs. `popSources ω A`: the sources of the population of `A`.
* `mscLineages σ ω A`: the lineages leaving the population of the cluster `A`. A leaf `{x}` holds
  the lineage of `x`, sampled at the height of the leaf; an internal cluster holds the lineages
  leaving its children. In each population, Kingman's coalescent (`coalescePopulation`) runs from
  the bottom of the branch to its top, reading the sources of that population. The populations are
  run from the leaves up.
* `mscGeneTree σ ω`: the gene tree, the first (and, above the root, the only) lineage leaving the
  root population.

## Main results

* `mscSourcesLaw_clock`, `mscSourcesLaw_pair`, `iIndepFun_mscClocks`, `iIndepFun_mscPairs`,
  `indepFun_mscClocks_mscPairs`: the waiting times are exponential with rates `C(k + 2, 2)`, the
  pairs are uniform, and all of them are independent.
* `measurePreserving_popSources`: the sources of the populations are independent, each with the law
  `popLaw` of the sources of one population.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Phylogenetics

variable (X : Type*) [Fintype X]

/-- The independent random sources of the coalescent of one gene on a species tree on `X`: for
each set `A` of taxa and each number `k + 2` of lineages (`k : Fin (card X)`), a waiting time and
the index of the coalescing pair among the `C(k + 2, 2)` pairs of `k + 2` lineages. -/
abbrev MSCSources : Type _ :=
  (Finset X → Fin (Fintype.card X) → ℝ) ×
    (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2))

/-- The law of the waiting times: independent, the one of population `A` with `k + 2` lineages
exponential with rate `C(k + 2, 2)`. -/
def mscClocksLaw : Measure (Finset X → Fin (Fintype.card X) → ℝ) :=
  Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
    expMeasure (coalescenceRate ((k : ℕ) + 2))

/-- The law of the choices of pairs: independent and uniform. -/
def mscPairsLaw :
    Measure (Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2)) :=
  Measure.pi fun _ : Finset X => Measure.pi fun k : Fin (Fintype.card X) =>
    uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2)))

/-- The law of the sources: the waiting times and, independently, the choices of pairs. -/
def mscSourcesLaw : Measure (MSCSources X) := (mscClocksLaw X).prod (mscPairsLaw X)

instance : IsProbabilityMeasure (mscClocksLaw X) := by
  unfold mscClocksLaw
  infer_instance

instance : IsProbabilityMeasure (mscPairsLaw X) := by
  unfold mscPairsLaw
  infer_instance

instance : IsProbabilityMeasure (mscSourcesLaw X) := by
  unfold mscSourcesLaw
  infer_instance

variable {X}

namespace MSCSources

/-- The waiting time of population `A` while `k + 2` lineages are in it. -/
def clock (ω : MSCSources X) (A : Finset X) (k : Fin (Fintype.card X)) : ℝ := ω.1 A k

/-- The index of the pair that coalesces in population `A` when it holds `k + 2` lineages. -/
def pair (ω : MSCSources X) (A : Finset X) (k : Fin (Fintype.card X)) :
    Fin (((k : ℕ) + 2).choose 2) := ω.2 A k

/-- The waiting time of population `A` while `n` lineages are in it (`0` when `n < 2`). -/
def wait (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then ω.clock A ⟨n - 2, h.2⟩ else 0

/-- The index, in `lineagePairs n`, of the pair that coalesces in population `A` while `n`
lineages are in it. -/
def pick (ω : MSCSources X) (A : Finset X) (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ n - 2 < Fintype.card X then (ω.pair A ⟨n - 2, h.2⟩ : ℕ) else 0

end MSCSources

@[fun_prop]
theorem measurable_mscClock (A : Finset X) (k : Fin (Fintype.card X)) :
    Measurable fun ω : MSCSources X => ω.clock A k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply A).comp measurable_fst)

@[fun_prop]
theorem measurable_mscPair (A : Finset X) (k : Fin (Fintype.card X)) :
    Measurable fun ω : MSCSources X => ω.pair A k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply A).comp measurable_snd)

/-- The waiting times: under `mscSourcesLaw`, the waiting time of a
population while `k + 2` lineages are in it is exponential with rate `C(k + 2, 2)`. -/
theorem mscSourcesLaw_clock (A : Finset X) (k : Fin (Fintype.card X)) :
    (mscSourcesLaw X).map (fun ω => ω.clock A k) =
      expMeasure (coalescenceRate ((k : ℕ) + 2)) := by
  have h : (fun ω : MSCSources X => ω.clock A k) =
      (fun x : Fin (Fintype.card X) → ℝ => x k) ∘
        (fun y : Finset X → Fin (Fintype.card X) → ℝ => y A) ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_fst, mscSourcesLaw, Measure.map_fst_prod,
    measure_univ, one_smul, mscClocksLaw, (measurePreserving_eval _ A).map_eq,
    (measurePreserving_eval _ k).map_eq]

/-- The coalescing pair: under `mscSourcesLaw`, the pair that
coalesces in a population holding `k + 2` lineages is uniform among the `C(k + 2, 2)` pairs. -/
theorem mscSourcesLaw_pair (A : Finset X) (k : Fin (Fintype.card X)) :
    (mscSourcesLaw X).map (fun ω => ω.pair A k) =
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))) := by
  have h : (fun ω : MSCSources X => ω.pair A k) =
      (fun x : (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2) => x k) ∘
        (fun y : Finset X → (k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2) => y A) ∘
          Prod.snd := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_snd, mscSourcesLaw, Measure.map_snd_prod,
    measure_univ, one_smul, mscPairsLaw, (measurePreserving_eval _ A).map_eq,
    (measurePreserving_eval _ k).map_eq]

/-- Independence of the waiting times: the waiting times of all the
populations and numbers of lineages are independent. -/
theorem iIndepFun_mscClocks :
    iIndepFun (fun (Ak : Finset X × Fin (Fintype.card X)) (ω : MSCSources X) =>
      ω.clock Ak.1 Ak.2) (mscSourcesLaw X) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => by fun_prop)]
  simp only [mscSourcesLaw_clock]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.2 fun Ak => measurable_mscClock Ak.1 Ak.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : ((fun ω : MSCSources X => fun Ak : Finset X × Fin (Fintype.card X) =>
      ω.clock Ak.1 Ak.2) ⁻¹' Set.univ.pi s) =
      (Set.univ.pi fun A => Set.univ.pi fun k => s (A, k)) ×ˢ Set.univ := by
    ext ω
    simp [MSCSources.clock, Prod.forall]
  rw [hpre, mscSourcesLaw, Measure.prod_prod, measure_univ, mul_one, mscClocksLaw,
    Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Independence of the choices of pairs: the coalescing pairs of all
the populations and numbers of lineages are independent. -/
theorem iIndepFun_mscPairs :
    iIndepFun (β := fun Ak : Finset X × Fin (Fintype.card X) => Fin (((Ak.2 : ℕ) + 2).choose 2))
      (fun Ak (ω : MSCSources X) => ω.pair Ak.1 Ak.2) (mscSourcesLaw X) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ => by fun_prop)]
  simp only [mscSourcesLaw_pair]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.2 fun Ak => measurable_mscPair Ak.1 Ak.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : ((fun ω : MSCSources X => fun Ak : Finset X × Fin (Fintype.card X) =>
      ω.pair Ak.1 Ak.2) ⁻¹' Set.univ.pi s) =
      Set.univ ×ˢ (Set.univ.pi fun A => Set.univ.pi fun k => s (A, k)) := by
    ext ω
    simp [MSCSources.pair, Prod.forall]
  rw [hpre, mscSourcesLaw, Measure.prod_prod, measure_univ, one_mul, mscPairsLaw,
    Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Independence of the waiting times and the pairs: the waiting
times are independent of the choices of the coalescing pairs. -/
theorem indepFun_mscClocks_mscPairs :
    IndepFun (fun ω : MSCSources X => ω.1) (fun ω : MSCSources X => ω.2) (mscSourcesLaw X) :=
  indepFun_prod measurable_id measurable_id

/-- The waiting times are nonnegative almost surely. -/
theorem ae_mscClock_nonneg : ∀ᵐ ω ∂(mscSourcesLaw X), ∀ A k, 0 ≤ ω.clock A k := by
  refine ae_all_iff.2 fun A => ae_all_iff.2 fun k => ?_
  have h := ae_nonneg_expMeasure (coalescenceRate ((k : ℕ) + 2))
  rw [← mscSourcesLaw_clock A k] at h
  exact ae_of_ae_map (measurable_mscClock A k).aemeasurable h

/-- The waiting times read by the construction are nonnegative almost surely. -/
theorem ae_mscWait_nonneg : ∀ᵐ ω ∂(mscSourcesLaw X), ∀ A n, 0 ≤ ω.wait A n := by
  filter_upwards [ae_mscClock_nonneg] with ω hω A n
  unfold MSCSources.wait
  split_ifs
  · exact hω _ _
  · exact le_rfl

section Populations

variable {X : Type*} [Fintype X]

/-- The sources of the population of `A`. -/
def popSources (ω : MSCSources X) (A : Finset X) : PopSources (Fintype.card X) :=
  fun k => (ω.1 A k, ω.2 A k)

/-- The sources of the coalescent from the sources of each population. -/
def ofPopSources (η : Finset X → PopSources (Fintype.card X)) : MSCSources X :=
  (fun A k => (η A k).1, fun A k => (η A k).2)

/-- The sources of each population of `ofPopSources η` are those of `η`. -/
@[simp] theorem popSources_ofPopSources (η : Finset X → PopSources (Fintype.card X))
    (A : Finset X) : popSources (ofPopSources η) A = η A := rfl

/-- The sources are recovered from the sources of each population. -/
theorem ofPopSources_popSources (ω : MSCSources X) :
    ofPopSources (fun A => popSources ω A) = ω := rfl

/-- `ofPopSources` is measurable. -/
theorem measurable_ofPopSources : Measurable (ofPopSources (X := X)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun k => ?_)
    (measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun k => ?_)
  · exact measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply A))
  · exact measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply A))

/-- **The sources of the populations are independent**, each with law `popLaw`. -/
theorem measurePreserving_popSources :
    MeasurePreserving (fun ω A => popSources ω A) (mscSourcesLaw X)
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)) := by
  have h1 := measurePreserving_pi_prodMk (ι := Finset X)
    (fun _ => Measure.pi fun k : Fin (Fintype.card X) =>
      expMeasure (coalescenceRate ((k : ℕ) + 2)))
    (fun _ => Measure.pi fun k : Fin (Fintype.card X) =>
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))
  have h2 : MeasurePreserving
      (fun x : Finset X → (Fin (Fintype.card X) → ℝ) ×
          ((k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2)) =>
        fun A k => ((x A).1 k, (x A).2 k))
      (Measure.pi fun _ : Finset X => (Measure.pi fun k : Fin (Fintype.card X) =>
        expMeasure (coalescenceRate ((k : ℕ) + 2))).prod (Measure.pi fun k : Fin (Fintype.card X) =>
          uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2)))))
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)) := by
    have hm := fun _ : Finset X => measurePreserving_pi_prodMk
      (fun k : Fin (Fintype.card X) => expMeasure (coalescenceRate ((k : ℕ) + 2)))
      (fun k : Fin (Fintype.card X) => uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))
    refine ⟨measurable_pi_iff.2 fun A => (hm A).measurable.comp (measurable_pi_apply A), ?_⟩
    rw [Measure.pi_map_pi fun A => (hm A).measurable.aemeasurable]
    congr 1
    funext A
    exact (hm A).map_eq
  exact h2.comp h1

end Populations

section GeneTree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The height, in CU, of the most recent common ancestor of the taxa `S` in the species tree
`σ`, with the root at height `0`: minus the total length of the branches above the clusters of `σ`
that contain `S`. -/
def speciesHeight (σ : SpeciesTree X) (S : Finset X) : ℝ :=
  -∑ B ∈ σ.clusters with S ⊆ B ∧ B ≠ univ, σ.length B

/-- The top of the population of the cluster `A`: the height of the parent of its node, `⊤` for
the root. -/
def populationTop (σ : SpeciesTree X) (A : Finset X) : WithTop ℝ :=
  if A = univ then ⊤ else ((speciesHeight σ A + σ.length A : ℝ) : WithTop ℝ)

/-- The lineages leaving the population of the cluster `A` of the species tree `σ`, for the
sources `ω`: the lineages entering it (the lineage of `x`, sampled at the height of the leaf, for
`A = {x}`; the lineages leaving its children otherwise) run Kingman's coalescent from the bottom
of its branch to its top. -/
def mscLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) : List (TimedTree X) :=
  coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
    ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
      (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1)
termination_by A.card
decreasing_by
  rename_i B
  exact Finset.card_lt_card (mem_childClusters.1 (Finset.mem_toList.1 B.2)).2.1

/-- **The gene tree** of one gene under the multispecies coalescent on the species tree `σ`, with
the heights of its nodes, as a function of the sources: the lineage leaving the root population
(Rannala and Yang 2003). -/
def mscGeneTree (σ : SpeciesTree X) (ω : MSCSources X) : TimedTree X :=
  (mscLineages σ ω univ).headD (.leaf (σ.nonempty_of_mem univ σ.univ_mem).choose 0)

end GeneTree

end Phylogenetics
