module

public import Phylogenetics.Coalescent.Times.Kingman
public import Phylogenetics.Coalescent.Times.DeathProcess
public import Phylogenetics.Coalescent.Absorption

/-!
# Kingman's coalescent with times, seen on the clusters of the forest

The clusters `o.1.2` of a forest of timed lineages with distinct taxa form a forest in the sense of
`Phylogenetics.IsForest`, whose roots are the taxa sets `o.1.1` of its trees
(`isForest_forestObs`, `roots_forestObs`); a coalescence of two trees adds the union of their taxa
sets to the clusters (`ForestObs.merge`), a merge of Kingman's coalescent on forests. Run on such a
forest from the height `t` to `t + ℓ`, Kingman's coalescent with times leaves a forest whose
clusters have the law of Kingman's coalescent on forests over the time `ℓ`
(`Phylogenetics.kingmanTransition ℓ`); run forever, the law `Phylogenetics.kingmanAbsorption`.

The proof is by induction on the number of trees, along the first step of the coalescent with times:
an exponential waiting time of rate `C(k, 2)`, then a uniformly chosen pair of the `k` trees
(`kingmanLaw_eq_bind`; Kingman 1982). On forests, the number of roots is the pure death process,
whose first step is `lintegral_deathProb_expMeasure`, and the merges follow the jump chain
(`kingmanTransition_apply`, `jumpMatrix_pow_succ_apply`, `kingmanAbsorption_first_step`).

[J. F. C. Kingman, *The coalescent*, Stochastic Process. Appl. 13 (1982) 235–248]

## Main results

* `isForest_forestObs`, `roots_forestObs`: the clusters of a forest with distinct taxa form a
  forest whose roots are the taxa sets of its trees.
* `kingmanLaw_clusters`: run from `t` to `t + ℓ`, the clusters of the forest have the law
  `kingmanTransition ℓ`.
* `kingmanLaw_top_clusters`: run forever, they have the law `kingmanAbsorption`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phylogenetics

/-! ### The clusters of a forest of timed lineages -/

section Forest

variable {Y : Type*} [DecidableEq Y]

omit [DecidableEq Y] in
/-- In a forest with distinct taxa, two trees with a common taxon are the same tree. -/
theorem ValidForest.eq_of_mem_leaves {L : List (TimedTree Y)} (hL : ValidForest L)
    {T T' : TimedTree Y} (hT : T ∈ L) (hT' : T' ∈ L) {y : Y} (hy : y ∈ T.tree.leaves)
    (hy' : y ∈ T'.tree.leaves) : T = T' := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hT
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hT'
  by_cases hab : a = b
  · subst hab
    rfl
  · exact (hL.disjoint_getElem hab ha hb hy hy').elim

omit [DecidableEq Y] in
/-- In a forest with distinct taxa, each tree has distinct taxa. -/
theorem ValidForest.nodup_leaves {L : List (TimedTree Y)} (hL : ValidForest L)
    {T : TimedTree Y} (hT : T ∈ L) : T.tree.leaves.Nodup :=
  (List.nodup_flatMap.1 hL).1 T hT

/-- The clusters of a forest are the clusters of its trees. -/
theorem mem_forestObs_clusters {L : List (TimedTree Y)} {C : Finset Y} :
    C ∈ (forestObs L).1.2 ↔ ∃ T ∈ L, C ∈ T.tree.clusters := by
  simp only [forestObs, Finset.mem_sup, List.mem_toFinset, List.mem_map, id]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hC⟩
    exact ⟨T, hT, hC⟩
  · rintro ⟨T, hT, hC⟩
    exact ⟨_, ⟨T, hT, rfl⟩, hC⟩

/-- The roots of a forest are the taxa sets of its trees. -/
theorem mem_forestObs_roots {L : List (TimedTree Y)} {R : Finset Y} :
    R ∈ (forestObs L).1.1 ↔ ∃ T ∈ L, T.tree.leafSet = R := by
  simp [forestObs]

/-- The clusters of a forest of lineages with distinct taxa form a forest. -/
theorem isForest_forestObs [Fintype Y] {L : List (TimedTree Y)} (hL : ValidForest L) :
    IsForest (forestObs L).1.2 := by
  refine ⟨fun C hC => ?_, fun C hC D hD => ?_⟩
  · obtain ⟨T, -, hC⟩ := mem_forestObs_clusters.1 hC
    exact GeneTree.nonempty_of_mem_clusters hC
  · obtain ⟨T, hT, hC⟩ := mem_forestObs_clusters.1 hC
    obtain ⟨T', hT', hD⟩ := mem_forestObs_clusters.1 hD
    by_cases hCD : Disjoint C D
    · exact Or.inr (Or.inr hCD)
    · obtain ⟨y, hyC, hyD⟩ := Finset.not_disjoint_iff.1 hCD
      obtain rfl : T = T' := hL.eq_of_mem_leaves hT hT'
        (GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters hC hyC))
        (GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters hD hyD))
      exact GeneTree.laminar_clusters (hL.nodup_leaves hT) C hC D hD

/-- The roots of the forest of clusters of a forest of lineages with distinct taxa are the taxa
sets of its trees. -/
theorem roots_forestObs [Fintype Y] {L : List (TimedTree Y)} (hL : ValidForest L) :
    roots (forestObs L).1.2 = (forestObs L).1.1 := by
  ext R
  rw [mem_roots, mem_forestObs_roots]
  constructor
  · rintro ⟨hR, hmax⟩
    obtain ⟨T, hT, hRT⟩ := mem_forestObs_clusters.1 hR
    exact ⟨T, hT, hmax _ (mem_forestObs_clusters.2 ⟨T, hT, GeneTree.leafSet_mem_clusters _⟩)
      (GeneTree.subset_leafSet_of_mem_clusters hRT)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨mem_forestObs_clusters.2 ⟨T, hT, GeneTree.leafSet_mem_clusters _⟩,
      fun B hB hTB => ?_⟩
    obtain ⟨T', hT', hB'⟩ := mem_forestObs_clusters.1 hB
    obtain ⟨y, hy⟩ := GeneTree.leafSet_nonempty T.tree
    obtain rfl : T = T' := hL.eq_of_mem_leaves hT hT' (GeneTree.mem_leafSet.1 hy)
      (GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters hB' (hTB hy)))
    exact Finset.Subset.antisymm (GeneTree.subset_leafSet_of_mem_clusters hB') hTB

/-- The clusters of a realizable forest form a forest. -/
theorem ForestObs.Realizable.isForest_clusters [Fintype Y] {o : ForestObs Y} (ho : o.Realizable) :
    IsForest o.1.2 := by
  obtain ⟨L, hL, rfl⟩ := ho
  exact isForest_forestObs hL

/-- The roots of the clusters of a realizable forest are the taxa sets of its trees. -/
theorem ForestObs.Realizable.roots_clusters [Fintype Y] {o : ForestObs Y} (ho : o.Realizable) :
    roots o.1.2 = o.1.1 := by
  obtain ⟨L, hL, rfl⟩ := ho
  exact roots_forestObs hL

end Forest

/-! ### The law of the clusters -/

section Clusters

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The forests with given clusters form a measurable set. -/
theorem measurableSet_clusters_eq (G : Finset (Finset Y)) :
    MeasurableSet {o : ForestObs Y | o.1.2 = G} :=
  (measurable_snd.comp measurable_fst) (measurableSet_singleton G)

omit [Fintype Y] in
/-- The point mass at `o` of the forests with the clusters `G`. -/
theorem indicator_clusters_eq (o : ForestObs Y) (G : Finset (Finset Y)) :
    Set.indicator {o' : ForestObs Y | o'.1.2 = G} 1 o =
      ENNReal.ofReal (if G = o.1.2 then 1 else 0) := by
  by_cases h : o.1.2 = G
  · rw [Set.indicator_of_mem (show o ∈ {o' : ForestObs Y | o'.1.2 = G} from h), ite_eq_left h.symm]
    simp
  · rw [Set.indicator_of_notMem (show o ∉ {o' : ForestObs Y | o'.1.2 = G} from h),
      ite_eq_right (Ne.symm h)]
    simp

/-- An average of masses given as reals. -/
private theorem natCast_inv_mul_sum_ofReal {α : Type*} {n : ℕ} (hn : n ≠ 0) (s : Finset α)
    {x : α → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (n : ℝ≥0∞)⁻¹ * ∑ i ∈ s, ENNReal.ofReal (x i) = ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i ∈ s, x i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← ENNReal.ofReal_sum_of_nonneg hx, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]

/-- The merges of a forest with `k ≥ 2` roots, run for the time `s`, reach the forest `G` with
`j` roots with total probability `C(k, 2) g_{k-1,j}(s) J^{k-j}(F, G)`. -/
theorem sum_merges_kingmanTransition {L : Type*} [Fintype L] [DecidableEq L]
    {F : Finset (Finset L)} (hF : IsForest F) (hk : 2 ≤ #(roots F)) (s : ℝ)
    (G : Finset (Finset L)) :
    ∑ G' ∈ merges F, kingmanTransition s G' G =
      deathProb (#(roots F) - 1) (#(roots G)) s *
        ((((#(roots F)).choose 2 : ℕ) : ℝ) * (jumpMatrix ^ (#(roots F) - #(roots G))) F G) := by
  have hm : ∀ G' ∈ merges F, kingmanTransition s G' G =
      deathProb (#(roots F) - 1) (#(roots G)) s *
        (jumpMatrix ^ (#(roots F) - 1 - #(roots G))) G' G := by
    intro G' hG'
    obtain ⟨hG'f, hcard, -⟩ := hF.of_mem_merges hG'
    rw [kingmanTransition_apply hG'f, show #(roots G') = #(roots F) - 1 by omega]
  rw [sum_congr rfl hm, ← mul_sum]
  by_cases hj : #(roots G) < #(roots F)
  · have hstep := jumpMatrix_pow_succ_apply hk (#(roots F) - 1 - #(roots G)) G
    rw [show #(roots F) - 1 - #(roots G) + 1 = #(roots F) - #(roots G) by omega] at hstep
    have hC : (((#(roots F)).choose 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    rw [hstep, mul_inv_cancel_left₀ hC]
  · rw [deathProb_eq_zero_of_lt (by omega), zero_mul, zero_mul]

variable [Nonempty Y]

/-- `kingmanLaw_clusters`, by induction on the number `k` of trees. -/
private theorem kingmanLaw_clusters_of_card :
    ∀ (k : ℕ) {o : ForestObs Y}, o.Realizable → o.1.1.card = k → ∀ (t ℓ : ℝ), 0 ≤ ℓ →
      ∀ G : Finset (Finset Y), kingmanLaw t ((t + ℓ : ℝ) : WithTop ℝ) o {o' | o'.1.2 = G} =
        ENNReal.ofReal (kingmanTransition ℓ o.1.2 G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro o ho hk t ℓ hℓ G
  have hF := ho.isForest_clusters
  have hr := ho.roots_clusters
  by_cases hk1 : k ≤ 1
  · rw [kingmanLaw_of_card_le_one ho (by omega),
      Measure.dirac_apply' _ (measurableSet_clusters_eq G),
      kingmanTransition_of_card_roots_le_one hF (by rw [hr]; omega), indicator_clusters_eq]
  have hk2 : 2 ≤ o.1.1.card := by omega
  have hk2' : 2 ≤ #(roots o.1.2) := by rw [hr]; exact hk2
  have hC0 : o.1.1.card.choose 2 ≠ 0 := (Nat.choose_pos hk2).ne'
  have hc0 : (0 : ℝ) < ((o.1.1.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  rw [kingmanLaw_eq_bind ho hk2, Measure.bind_apply (measurableSet_clusters_eq G)
    (measurable_kingmanStep _ _ _).aemeasurable,
    show coalescenceRate o.1.1.card = ((o.1.1.card.choose 2 : ℕ) : ℝ) from rfl]
  -- the first step: the coalescence of a pair before `t + ℓ`, or none
  have hstep : ∀ w, kingmanStep t ((t + ℓ : ℝ) : WithTop ℝ) o w {o' | o'.1.2 = G} =
      if w < ℓ then ENNReal.ofReal ((((o.1.1.card.choose 2 : ℕ) : ℝ))⁻¹ *
        ∑ G' ∈ merges o.1.2, kingmanTransition (ℓ - w) G' G)
      else ENNReal.ofReal (if G = o.1.2 then 1 else 0) := by
    intro w
    rw [kingmanStep_apply _ _ _ _ (measurableSet_clusters_eq G)]
    have hlt : ((t + w : ℝ) : WithTop ℝ) < ((t + ℓ : ℝ) : WithTop ℝ) ↔ w < ℓ := by
      rw [WithTop.coe_lt_coe]
      constructor <;> intro h <;> linarith
    by_cases hw : w < ℓ
    · rw [ite_eq_left (hlt.2 hw), ite_eq_left hw, hF.sum_merges, hr]
      have hx : ∀ P ∈ o.1.1.powersetCard 2,
          0 ≤ kingmanTransition (ℓ - w) (insert (P.sup id) o.1.2) G :=
        fun P _ => kingmanTransition_nonneg (by linarith) _ _
      rw [← natCast_inv_mul_sum_ofReal hC0 _ hx]
      congr 1
      refine sum_congr rfl fun P hP => ?_
      have h := ih _ (by have := ho.card_merge hP (t + w); omega) (ho.merge hP (t + w)) rfl
        (t + w) (ℓ - w) (by linarith) G
      rw [show t + w + (ℓ - w) = t + ℓ by ring] at h
      exact h
    · rw [ite_eq_right (fun h => hw (hlt.1 h)), ite_eq_right hw, indicator_clusters_eq]
  by_cases hGF : G = o.1.2
  · -- no coalescence before `t + ℓ`
    have h0 : ∀ w, w < ℓ → ∑ G' ∈ merges o.1.2, kingmanTransition (ℓ - w) G' G = 0 := by
      intro w _
      refine sum_eq_zero fun G' hG' => ?_
      by_contra hne
      obtain ⟨hG'f, hcard, -⟩ := hF.of_mem_merges hG'
      have := (kingmanTransition_support hG'f hne).2.2.2
      rw [hGF] at this
      omega
    have hfun : ∀ w, kingmanStep t ((t + ℓ : ℝ) : WithTop ℝ) o w {o' | o'.1.2 = G} =
        (Set.Ici ℓ).indicator 1 w := by
      intro w
      rw [hstep w]
      by_cases hw : w < ℓ
      · rw [ite_eq_left hw, h0 w hw, mul_zero, ENNReal.ofReal_zero,
          Set.indicator_of_notMem (show w ∉ Set.Ici ℓ from fun h => absurd h (not_le.2 hw))]
      · rw [ite_eq_right hw, ite_eq_left hGF, ENNReal.ofReal_one,
          Set.indicator_of_mem (show w ∈ Set.Ici ℓ from le_of_not_gt hw), Pi.one_apply]
    have := isProbabilityMeasure_expMeasure hc0
    rw [lintegral_congr hfun, lintegral_indicator_one measurableSet_Ici, hGF,
      kingmanTransition_apply_self hF, hr, ← ofReal_measureReal (measure_ne_top _ _),
      expMeasure_real_Ici hc0 hℓ]
  · -- a coalescence before `t + ℓ`: the number of roots and the jump chain
    set j := #(roots G)
    have hfun : ∀ w, kingmanStep t ((t + ℓ : ℝ) : WithTop ℝ) o w {o' | o'.1.2 = G} =
        (Set.Iio ℓ).indicator (fun w => ENNReal.ofReal (deathProb (o.1.1.card - 1) j (ℓ - w)) *
          ENNReal.ofReal ((jumpMatrix ^ (o.1.1.card - j)) o.1.2 G)) w := by
      intro w
      rw [hstep w]
      by_cases hw : w < ℓ
      · rw [ite_eq_left hw, Set.indicator_of_mem (show w ∈ Set.Iio ℓ from hw),
          sum_merges_kingmanTransition hF hk2' (ℓ - w) G, hr, ← ENNReal.ofReal_mul
            (deathProb_nonneg _ _ (by linarith))]
        congr 1
        rw [mul_left_comm, inv_mul_cancel_left₀ hc0.ne']
      · rw [ite_eq_right hw, ite_eq_right hGF, ENNReal.ofReal_zero,
          Set.indicator_of_notMem (show w ∉ Set.Iio ℓ from hw)]
    rw [lintegral_congr hfun, lintegral_indicator measurableSet_Iio,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, kingmanTransition_apply hF, hr]
    by_cases hj : j < o.1.1.card
    · rw [lintegral_deathProb_expMeasure hk2 hj hℓ, ← ENNReal.ofReal_mul (deathProb_nonneg _ _ hℓ)]
    · -- no forest with at least as many roots is reached
      have hz : (jumpMatrix ^ (o.1.1.card - j)) o.1.2 G = 0 ∨ deathProb o.1.1.card j ℓ = 0 := by
        rcases eq_or_lt_of_le (not_lt.1 hj) with h | h
        · left
          rw [← h, Nat.sub_self, pow_zero, Matrix.one_apply_ne (Ne.symm hGF)]
        · exact Or.inr (deathProb_eq_zero_of_lt h ℓ)
      have hd : Set.EqOn (fun w => ENNReal.ofReal (deathProb (o.1.1.card - 1) j (ℓ - w)))
          (fun _ => 0) (Set.Iio ℓ) := fun w _ => by
        dsimp only
        rw [deathProb_eq_zero_of_lt (by omega), ENNReal.ofReal_zero]
      have hz' : deathProb o.1.1.card (#(roots G)) ℓ *
          (jumpMatrix ^ (o.1.1.card - #(roots G))) o.1.2 G = 0 := by
        rcases hz with hz | hz
        · exact mul_eq_zero_of_right _ hz
        · exact mul_eq_zero_of_left hz _
      rw [setLIntegral_congr_fun measurableSet_Iio hd, lintegral_zero, zero_mul, hz',
        ENNReal.ofReal_zero]

/-- `kingmanLaw_top_clusters`, by induction on the number `k` of trees. -/
private theorem kingmanLaw_top_clusters_of_card :
    ∀ (k : ℕ) {o : ForestObs Y}, o.Realizable → o.1.1.card = k → ∀ (t : ℝ)
      (G : Finset (Finset Y)),
      kingmanLaw t ⊤ o {o' | o'.1.2 = G} = ENNReal.ofReal (kingmanAbsorption o.1.2 G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro o ho hk t G
  have hF := ho.isForest_clusters
  have hr := ho.roots_clusters
  by_cases hk1 : k ≤ 1
  · rw [kingmanLaw_of_card_le_one ho (by omega),
      Measure.dirac_apply' _ (measurableSet_clusters_eq G),
      kingmanAbsorption_of_card_roots_le_one hF (by rw [hr]; omega), indicator_clusters_eq]
  have hk2 : 2 ≤ o.1.1.card := by omega
  have hk2' : 2 ≤ #(roots o.1.2) := by rw [hr]; exact hk2
  have hC0 : o.1.1.card.choose 2 ≠ 0 := (Nat.choose_pos hk2).ne'
  have hc0 : (0 : ℝ) < ((o.1.1.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  rw [kingmanLaw_eq_bind ho hk2, Measure.bind_apply (measurableSet_clusters_eq G)
    (measurable_kingmanStep _ _ _).aemeasurable,
    show coalescenceRate o.1.1.card = ((o.1.1.card.choose 2 : ℕ) : ℝ) from rfl]
  -- above the root, the first coalescence always comes
  have hstep : ∀ w, kingmanStep t ⊤ o w {o' | o'.1.2 = G} =
      ENNReal.ofReal ((((o.1.1.card.choose 2 : ℕ) : ℝ))⁻¹ *
        ∑ G' ∈ merges o.1.2, kingmanAbsorption G' G) := by
    intro w
    rw [kingmanStep_apply _ _ _ _ (measurableSet_clusters_eq G), ite_eq_left (WithTop.coe_lt_top _),
      hF.sum_merges, hr]
    have hx : ∀ P ∈ o.1.1.powersetCard 2,
        0 ≤ kingmanAbsorption (insert (P.sup id) o.1.2) G :=
      fun P hP => kingmanAbsorption_nonneg (ho.merge hP 0).isForest_clusters G
    rw [← natCast_inv_mul_sum_ofReal hC0 _ hx]
    congr 1
    refine sum_congr rfl fun P hP => ?_
    exact ih _ (by have := ho.card_merge hP (t + w); omega) (ho.merge hP (t + w)) rfl (t + w) G
  have := isProbabilityMeasure_expMeasure hc0
  rw [lintegral_congr hstep, lintegral_const, measure_univ, mul_one,
    kingmanAbsorption_first_step hF hk2' G, hr]

/-- **Kingman's coalescent with times, on the clusters of the forest.** Run on a realizable forest
`o` from the height `t` to `t + ℓ`, `ℓ ≥ 0`, Kingman's coalescent with times leaves a forest whose
clusters are `G` with probability `kingmanTransition ℓ o.1.2 G`. -/
theorem kingmanLaw_clusters {o : ForestObs Y} (ho : o.Realizable) (t : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (G : Finset (Finset Y)) :
    kingmanLaw t ((t + ℓ : ℝ) : WithTop ℝ) o {o' | o'.1.2 = G} =
      ENNReal.ofReal (kingmanTransition ℓ o.1.2 G) :=
  kingmanLaw_clusters_of_card _ ho rfl t ℓ hℓ G

/-- **Kingman's coalescent with times above the root, on the clusters of the forest.** Run forever
on a realizable forest `o`, Kingman's coalescent with times leaves a forest whose clusters are `G`
with probability `kingmanAbsorption o.1.2 G`. -/
theorem kingmanLaw_top_clusters {o : ForestObs Y} (ho : o.Realizable) (t : ℝ)
    (G : Finset (Finset Y)) :
    kingmanLaw t ⊤ o {o' | o'.1.2 = G} = ENNReal.ofReal (kingmanAbsorption o.1.2 G) :=
  kingmanLaw_top_clusters_of_card _ ho rfl t G

end Clusters

end Phylogenetics
