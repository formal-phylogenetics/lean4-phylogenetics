module

public import Phylogenetics.Coalescent.Times.Measurable
public import Phylogenetics.ForMathlib.Probability.Distributions.Exponential

/-!
# The law of Kingman's coalescent with times on a forest, and its consistency under sampling

`kingmanLaw t top o`: the law of the forest left at the top `top` of a population by Kingman's
coalescent run from height `t` on a forest of timed lineages on the taxa `Y` whose observation
(`forestObs`) is `o`. It is defined on a forest `decodeForest o` with that observation; any forest
with distinct taxa gives the same law (`kingmanLaw_forestObs`): the law depends only on the forest,
not on the order of the lineages, which is the exchangeability of Kingman's coalescent.

The consistency of Kingman's coalescent under sampling is due to Kingman (1982): the genealogy of a
subset of the lineages is again Kingman's coalescent.

[J. F. C. Kingman, *The coalescent*, Stochastic Process. Appl. 13 (1982) 235–248]

## Main results

* `kingmanLaw_eq_bind`: the first step. With `m ≥ 2` lineages, after an exponential time of rate
  `C(m, 2)` a uniformly chosen pair of the trees of the forest coalesces (if before the top).
* `popLaw_map_restrictLineages_popRun`: **Kingman's coalescent is consistent under sampling.** In
  one population, the forest of the marked lineages left by the coalescent on all the lineages has
  the law of the coalescent run on the marked lineages alone.
* `kingmanLaw_bind_kingmanLaw`: two populations one above the other, with no lineage entering in
  between, run the coalescent of a single population for the total length.
* `map_forestObs_restrictLineages_popRun`, `pi_map_forestObs_restrictLineages_popRun`: a
  population whose sources are independent of the lineages entering it.
* `pi_map_union`: the union of two forests that depend on disjoint sets of populations has the law
  of the union of independent forests.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phylogenetics

section Kingman

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- The law of the forest left at the top `top` of a population by Kingman's coalescent run from
height `t` on a forest of lineages on `0, 1, 2, 3` with observation `o`. -/
def kingmanLaw (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) : Measure (ForestObs Y) :=
  (popLaw (Fintype.card Y)).map fun s => forestObs (popRun top t (decodeForest o) s)

/-- `kingmanLaw` is a probability measure. -/
instance (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) :
    IsProbabilityMeasure (kingmanLaw t top o) := by
  unfold kingmanLaw
  infer_instance

/-- The forest left by Kingman's coalescent on a good forest, as a function of the start and of the
sources, is measurable. -/
theorem measurable_forestObs_popRun {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {L : Ω → List (TimedTree Y)} (hL : GoodForest L) {t : Ω → ℝ} (ht : Measurable t)
    (top : WithTop ℝ) :
    Measurable fun p : Ω × PopSources N => forestObs (popRun top (t p.1) (L p.1) p.2) :=
  GoodForest.measurable_forestObs (GoodForest.popRun measurable_snd top (Classical.arbitrary Y)
    (ht.comp measurable_fst)
    ⟨fun ts => measurable_fst (hL.tree ts), fun i C => (hL.height i C).comp measurable_fst⟩)

omit [Fintype Y] [Nonempty Y] in
/-- The forest after the trees with the taxa sets of `P` coalesce, as a function of the height, is
measurable. From lean4-caster (`Caster/Hudson/Kingman.lean`, `hudson_measurable_merge`),
<https://github.com/formal-phylogenetics>. -/
theorem ForestObs.measurable_merge (o : ForestObs Y) (P : Finset (Finset Y)) :
    Measurable fun t : ℝ => o.merge P t := by
  refine Measurable.prodMk measurable_const (measurable_pi_iff.2 fun D => ?_)
  simp only [Function.update_apply]
  split_ifs
  · exact measurable_id
  · exact measurable_const

/-- The probability of a measurable set under `kingmanLaw t top o` is measurable in `t` and
`o`. -/
theorem Measurable.kingmanLaw_apply {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    {g : α → ForestObs Y} (hf : Measurable f) (hg : Measurable g) (top : WithTop ℝ)
    {B : Set (ForestObs Y)} (hB : MeasurableSet B) :
    Measurable fun a => kingmanLaw (f a) top (g a) B := by
  have hm := measurable_forestObs_popRun (Ω := α) (N := Fintype.card Y) (GoodForest.decode hg) hf
    top
  have : (fun a => kingmanLaw (f a) top (g a) B) =
      fun a => popLaw (Fintype.card Y) (Prod.mk a ⁻¹'
        {q : α × PopSources (Fintype.card Y) |
          forestObs (popRun top (f q.1) (decodeForest (g q.1)) q.2) ∈ B}) := by
    funext a
    have hma : Measurable fun s : PopSources (Fintype.card Y) =>
        forestObs (popRun top (f a) (decodeForest (g a)) s) :=
      hm.comp measurable_prodMk_left
    rw [kingmanLaw, Measure.map_apply hma hB]
    rfl
  rw [this]
  exact measurable_measure_prodMk_left (hm hB)

/-- **The law of the coalescent depends only on the forest** (exchangeability): two forests with
distinct taxa and the same observation give the same law. -/
theorem popLaw_map_forestObs_popRun_eq :
    ∀ (m : ℕ) {L₁ L₂ : List (TimedTree Y)}, L₁.length = m → ValidForest L₁ →
      ValidForest L₂ → forestObs L₁ = forestObs L₂ → ∀ (top : WithTop ℝ) (t : ℝ),
      (popLaw (Fintype.card Y)).map (fun s => forestObs (popRun top t L₁ s)) =
        (popLaw (Fintype.card Y)).map (fun s => forestObs (popRun top t L₂ s)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L₁ L₂ hm h₁ h₂ h top t
  have hlen : L₂.length = m := by
    rw [← card_forestObs_roots h₂, ← h, card_forestObs_roots h₁, hm]
  have hmeas : ∀ (t' : ℝ) (L : List (TimedTree Y)),
      Measurable fun s : PopSources (Fintype.card Y) => forestObs (popRun top t' L s) := fun t' L =>
    GoodForest.measurable_forestObs (GoodForest.popRun measurable_id top (Classical.arbitrary Y)
      measurable_const
      (GoodForest.const L))
  by_cases hm1 : m ≤ 1
  · have e : ∀ L : List (TimedTree Y), L.length ≤ 1 →
        (fun s : PopSources (Fintype.card Y) => forestObs (popRun top t L s)) =
          fun _ => forestObs L := by
      intro L hL
      funext s
      rw [popRun_of_length_le_one top t hL]
    rw [e L₁ (by omega), e L₂ (by omega), h]
  · ext B hB
    rw [Measure.map_apply (hmeas _ _) hB, Measure.map_apply (hmeas _ _) hB]
    show popLaw (Fintype.card Y) {s | forestObs (popRun top t L₁ s) ∈ B} =
      popLaw (Fintype.card Y) {s | forestObs (popRun top t L₂ s) ∈ B}
    have hle : ∀ L : List (TimedTree Y), ValidForest L → L.length ≤ Fintype.card Y + 1 :=
      fun L hL => hL.length_le.trans (Nat.le_succ _)
    have hΦ : ∀ (L : List (TimedTree Y)) (q : ℕ),
        Measurable fun p : ℝ × PopSources (Fintype.card Y) =>
        forestObs (popRun top (t + p.1) (mergeLineages L (pairAt L.length q).1
          (pairAt L.length q).2 (t + p.1)) p.2) := by
      intro L q
      exact measurable_forestObs_popRun (Ω := ℝ) ((GoodForest.const L).merge _ _
        (measurable_const.add measurable_id) (Classical.arbitrary Y))
        (measurable_const.add measurable_id) top
    rw [popLaw_setOf_popRun top t (by omega) (hle L₁ h₁) _ (hΦ L₁) hB,
      popLaw_setOf_popRun top t (by omega) (hle L₂ h₂) _ (hΦ L₂) hB, hm, hlen]
    refine lintegral_congr fun w => ?_
    congr 1
    -- the law after the first coalescence depends only on the forest after it
    let G : ForestObs Y → ℝ≥0∞ := fun o' =>
      if ((t + w : ℝ) : WithTop ℝ) < top then
        popLaw (Fintype.card Y) {s | forestObs (popRun top (t + w) (decodeForest o') s) ∈ B}
      else B.indicator 1 (forestObs L₁)
    have hstep : ∀ L : List (TimedTree Y), ValidForest L → L.length = m →
        forestObs L = forestObs L₁ → ∀ q ∈ range (m.choose 2),
        (if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw (Fintype.card Y) {s | forestObs (popRun top (t + w) (mergeLineages L (pairAt m q).1
            (pairAt m q).2 (t + w)) s) ∈ B}
        else B.indicator 1 (forestObs L)) =
        G (forestObs (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w))) := by
      intro L hL hLm hLo q hq
      simp only [G, hLo]
      split_ifs
      · have hp := pairAt_lt (Finset.mem_range.1 hq)
        have hp2 : (pairAt m q).2 < L.length := lt_of_lt_of_eq hp.2 hLm.symm
        have hlenM := length_mergeLineages hp.1 hp2 (t + w)
        have hvM : ValidForest (mergeLineages L (pairAt m q).1 (pairAt m q).2 (t + w)) :=
          (lineageTaxa_mergeLineages_perm hp.1 hp2 (t + w)).nodup_iff.2 hL
        have hdec := decodeForest_spec hvM
        have := congrArg (fun μ : Measure (ForestObs Y) => μ B)
          (ih _ (by omega) hlenM hvM hdec.1 hdec.2.symm top (t + w))
        simp only [Measure.map_apply (hmeas _ _) hB] at this
        exact this
      · rfl
    rw [Finset.sum_congr rfl (hstep L₁ h₁ hm rfl), Finset.sum_congr rfl (hstep L₂ h₂ hlen h.symm)]
    have e1 := sum_forestObs_mergeLineages h₁ (t + w) G
    have e2 := sum_forestObs_mergeLineages h₂ (t + w) G
    rw [hm] at e1
    rw [hlen] at e2
    rw [e1, e2, h]

/-- The law of the coalescent on a forest with distinct taxa is `kingmanLaw` of its
observation. -/
theorem kingmanLaw_forestObs {L : List (TimedTree Y)} (hL : ValidForest L)
    (top : WithTop ℝ) (t : ℝ) :
    kingmanLaw t top (forestObs L) =
      (popLaw (Fintype.card Y)).map fun s => forestObs (popRun top t L s) := by
  have hdec := decodeForest_spec hL
  exact popLaw_map_forestObs_popRun_eq _ rfl hdec.1 hL hdec.2 top t

/-! ### The first step of the coalescent on a forest -/

/-- The first step of Kingman's coalescent on the forest `o`, after the waiting time `w`: if
`t + w` is below the top, the trees of a uniformly chosen pair coalesce at `t + w` and the
coalescent goes on; otherwise the forest leaves the population unchanged. -/
def kingmanStep (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) (w : ℝ) :
    Measure (ForestObs Y) :=
  if ((t + w : ℝ) : WithTop ℝ) < top then
    ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ P ∈ o.1.1.powersetCard 2, kingmanLaw (t + w) top (o.merge P (t + w))
  else Measure.dirac o

omit [Nonempty Y] in
/-- The probability of a measurable set under `kingmanStep`. -/
theorem kingmanStep_apply (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) (w : ℝ)
    {B : Set (ForestObs Y)} (hB : MeasurableSet B) :
    kingmanStep t top o w B =
      if ((t + w : ℝ) : WithTop ℝ) < top then
        ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ P ∈ o.1.1.powersetCard 2, kingmanLaw (t + w) top (o.merge P (t + w)) B
      else B.indicator 1 o := by
  unfold kingmanStep
  split_ifs
  · rw [smul_apply, sum_apply, smul_eq_mul]
  · rw [Measure.dirac_apply' _ hB]

/-- The probability of a measurable set under `kingmanStep` is measurable in the waiting time. -/
theorem measurable_kingmanStep_apply (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y)
    {B : Set (ForestObs Y)} (hB : MeasurableSet B) :
    Measurable fun w => kingmanStep t top o w B := by
  have e : (fun w => kingmanStep t top o w B) = fun w =>
      if ((t + w : ℝ) : WithTop ℝ) < top then
        ((o.1.1.card.choose 2 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ P ∈ o.1.1.powersetCard 2, kingmanLaw (t + w) top (o.merge P (t + w)) B
      else B.indicator 1 o := funext fun w => kingmanStep_apply t top o w hB
  have htw : Measurable fun w : ℝ => t + w := measurable_const_add t
  rw [e]
  refine Measurable.ite (htw.measurableSet_coe_lt top)
    (Measurable.const_mul (Finset.measurable_sum _ fun P _ => ?_) _) measurable_const
  exact Measurable.kingmanLaw_apply htw ((measurable_forestObs_merge o P).comp htw) top hB

/-- `kingmanStep` is a measurable function of the waiting time. -/
theorem measurable_kingmanStep (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) :
    Measurable (kingmanStep t top o) :=
  Measure.measurable_of_measurable_coe _ fun _ hB => measurable_kingmanStep_apply t top o hB

omit [Nonempty Y] in
/-- Starting later by `w` is waiting `w` longer. -/
theorem kingmanStep_add (t w w' : ℝ) (top : WithTop ℝ) (o : ForestObs Y) :
    kingmanStep (t + w) top o w' = kingmanStep t top o (w + w') := by
  simp only [kingmanStep, add_assoc]

/-- With at most one tree, nothing happens. -/
theorem kingmanLaw_of_card_le_one {o : ForestObs Y} (ho : o.Realizable)
    (h : o.1.1.card ≤ 1) (t : ℝ) (top : WithTop ℝ) : kingmanLaw t top o = Measure.dirac o := by
  obtain ⟨L, hL, rfl⟩ := ho
  rw [card_forestObs_roots hL] at h
  rw [kingmanLaw_forestObs hL]
  have e : (fun s : PopSources (Fintype.card Y) => forestObs (popRun top t L s)) =
      fun _ => forestObs L := by
    funext s
    rw [popRun_of_length_le_one top t h]
  rw [e, Measure.map_const, measure_univ, one_smul]

/-- An average of a constant. From lean4-wastral (`Wastral/Length/MSCTimes/Kingman.lean`,
`sum_range_const_div`), <https://github.com/formal-phylogenetics>. -/
theorem sum_range_const_div {n : ℕ} (hn : n ≠ 0) (x : ℝ≥0∞) :
    (∑ _q ∈ range n, x) / (n : ℝ≥0∞) = x := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]

/-- **The first step of Kingman's coalescent on a forest** with `m ≥ 2` trees: an exponential
time of rate `C(m, 2)`, then `kingmanStep`. -/
theorem kingmanLaw_eq_bind {o : ForestObs Y} (ho : o.Realizable) (h : 2 ≤ o.1.1.card)
    (t : ℝ) (top : WithTop ℝ) :
    kingmanLaw t top o = (expMeasure (coalescenceRate o.1.1.card)).bind (kingmanStep t top o) := by
  obtain ⟨L, hL, rfl⟩ := ho
  rw [card_forestObs_roots hL] at h ⊢
  have hmeas : ∀ (t' : ℝ) (M : List (TimedTree Y)),
      Measurable fun s : PopSources (Fintype.card Y) => forestObs (popRun top t' M s) := fun t' M =>
    GoodForest.measurable_forestObs (GoodForest.popRun measurable_id top (Classical.arbitrary Y)
      measurable_const
      (GoodForest.const M))
  ext B hB
  rw [kingmanLaw_forestObs hL, Measure.map_apply (hmeas _ _) hB,
    Measure.bind_apply hB (measurable_kingmanStep t top _).aemeasurable]
  show popLaw (Fintype.card Y) {s | forestObs (popRun top t L s) ∈ B} = _
  rw [popLaw_setOf_popRun top t h (hL.length_le.trans (Nat.le_succ _)) _ (fun q =>
      measurable_forestObs_popRun (Ω := ℝ) ((GoodForest.const L).merge _ _
        (measurable_const.add measurable_id) (Classical.arbitrary Y))
        (measurable_const.add measurable_id) top) hB]
  refine lintegral_congr fun w => ?_
  rw [kingmanStep_apply t top _ w hB, card_forestObs_roots hL]
  split_ifs with hgo
  · have hq : ∀ q ∈ range (L.length.choose 2),
        popLaw (Fintype.card Y) {s | forestObs (popRun top (t + w)
          (mergeLineages L (pairAt L.length q).1 (pairAt L.length q).2 (t + w)) s) ∈ B} =
        kingmanLaw (t + w) top (forestObs (mergeLineages L (pairAt L.length q).1
          (pairAt L.length q).2 (t + w))) B := by
      intro q hq
      have hp := pairAt_lt (Finset.mem_range.1 hq)
      have hv := (lineageTaxa_mergeLineages_perm hp.1 hp.2 (t + w)).nodup_iff.2 hL
      rw [kingmanLaw_forestObs hv, Measure.map_apply (hmeas _ _) hB]
      rfl
    rw [Finset.sum_congr rfl hq, sum_forestObs_mergeLineages hL (t + w)
      (fun o' => kingmanLaw (t + w) top o' B), ENNReal.div_eq_inv_mul]
  · exact sum_range_const_div (Nat.choose_pos h).ne' _

/-! ### Consistency under sampling -/

/-- The top of a population, with heights measured from `c`. -/
def shiftTop (top : WithTop ℝ) (c : ℝ) : WithTop ℝ := top.map (· - c)

/-- Measuring heights from `c` keeps the comparison with the top of a population. -/
theorem coe_sub_lt_shiftTop_iff (y c : ℝ) (top : WithTop ℝ) :
    ((y - c : ℝ) : WithTop ℝ) < shiftTop top c ↔ (y : WithTop ℝ) < top := by
  cases top with
  | top => simp only [shiftTop, WithTop.map_top, WithTop.coe_lt_top]
  | coe a =>
    simp only [shiftTop, WithTop.map_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

/-- **Kingman's coalescent is consistent under sampling** (Kingman 1982). In one population, the
forest that the marked lineages leave, run with all the lineages, has the law of Kingman's
coalescent run on the marked lineages alone: the forest of the marked lineages entering it, at the
heights measured from `c`. The proof is by induction on the number of lineages: the first
coalescence comes after an exponential time of rate `r = C(i, 2)` and merges two marked lineages
with probability `a / r`, `a = C(j, 2)`; otherwise the marked forest is unchanged and the
coalescent starts again (`lintegral_expMeasure_natCast_eq_mix`). -/
theorem popLaw_map_restrictLineages_popRun {X : Type*} [DecidableEq X] [Fintype X] {N : ℕ}
    {g : X → Option Y} (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ)
    (top : WithTop ℝ) :
    ∀ (i : ℕ) (t : ℝ) {L : List (TimedTree X)}, L.length = i → ValidForest L →
      L.length ≤ N + 1 →
      (popLaw N).map (fun s => forestObs (restrictLineages g c (popRun top t L s))) =
        kingmanLaw (t - c) (shiftTop top c) (forestObs (restrictLineages g c L)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro t L hi hL hLN
  have hR : ValidForest (restrictLineages g c L) := hL.restrictLineages hg c
  have hRo : (forestObs (restrictLineages g c L)).Realizable := ⟨_, hR, rfl⟩
  by_cases hi1 : i ≤ 1
  · have e : (fun s : PopSources N => forestObs (restrictLineages g c (popRun top t L s))) =
        fun _ => forestObs (restrictLineages g c L) := by
      funext s
      rw [popRun_of_length_le_one top t (by omega)]
    have hlenR : (restrictLineages g c L).length ≤ 1 :=
      (List.length_filterMap_le _ _).trans (by omega)
    rw [e, Measure.map_const, measure_univ, one_smul,
      kingmanLaw_of_card_le_one hRo (by rwa [card_forestObs_roots hR])]
  · obtain ⟨x⟩ : Nonempty X := by
      obtain ⟨T, -⟩ := List.exists_mem_of_ne_nil L (by rintro rfl; simp at hi; omega)
      obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil _ T.tree.leaves_ne_nil
      exact ⟨x⟩
    have hmeasN : ∀ (t' : ℝ) (M : List (TimedTree X)), Measurable fun s : PopSources N =>
        forestObs (restrictLineages g c (popRun top t' M s)) := fun t' M =>
      (GoodForest.popRun measurable_id top x measurable_const
        (GoodForest.const M)).measurable_forestObs_restrictLineages g c
    set oR := forestObs (restrictLineages g c L) with hoR
    set j := (restrictLineages g c L).length with hj
    have hji : j ≤ i := hi ▸ List.length_filterMap_le _ _
    have hcard : oR.1.1.card = j := card_forestObs_roots hR
    have hΦ : ∀ q : ℕ, Measurable fun p : ℝ × PopSources N =>
        forestObs (restrictLineages g c (popRun top (t + p.1) (mergeLineages L
          (pairAt L.length q).1 (pairAt L.length q).2 (t + p.1)) p.2)) := fun q =>
      GoodForest.measurable_forestObs_restrictLineages
        (GoodForest.popRun measurable_snd top x (measurable_const.add measurable_fst)
          ((GoodForest.const L).merge _ _ (measurable_const.add measurable_fst) x)) g c
    ext B hB
    rw [Measure.map_apply (hmeasN t L) hB]
    show popLaw N {s | forestObs (restrictLineages g c (popRun top t L s)) ∈ B} = _
    rw [popLaw_setOf_popRun top t (by omega) hLN (fun M => forestObs (restrictLineages g c M)) hΦ
      hB, hi]
    rw [← hoR]
    -- the law after the first coalescence, by induction
    let G : ℝ → ForestObs Y → ℝ≥0∞ := fun w o' =>
      if ((t + w : ℝ) : WithTop ℝ) < top then kingmanLaw (t + w - c) (shiftTop top c) o' B
      else B.indicator 1 oR
    have hstep : ∀ w, ∀ q ∈ range (i.choose 2),
        (if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw N {s | forestObs (restrictLineages g c (popRun top (t + w) (mergeLineages L
            (pairAt i q).1 (pairAt i q).2 (t + w)) s)) ∈ B}
        else B.indicator 1 oR) =
        G w (forestObs (restrictLineages g c (mergeLineages L (pairAt i q).1 (pairAt i q).2
          (t + w)))) := by
      intro w q hq
      simp only [G]
      split_ifs
      · have hp := pairAt_lt (Finset.mem_range.1 hq)
        have hp2 : (pairAt i q).2 < L.length := lt_of_lt_of_eq hp.2 hi.symm
        have hlenM := length_mergeLineages hp.1 hp2 (t + w)
        have hvM : ValidForest (mergeLineages L (pairAt i q).1 (pairAt i q).2 (t + w)) :=
          (lineageTaxa_mergeLineages_perm hp.1 hp2 (t + w)).nodup_iff.2 hL
        have := congrArg (fun μ : Measure (ForestObs Y) => μ B)
          (ih (i - 1) (by omega) (t + w) (by omega) hvM (by omega))
        simp only [Measure.map_apply (hmeasN _ _) hB] at this
        exact this
      · rfl
    have hsum : ∀ w, (∑ q ∈ range (i.choose 2),
        (if ((t + w : ℝ) : WithTop ℝ) < top then
          popLaw N {s | forestObs (restrictLineages g c (popRun top (t + w) (mergeLineages L
            (pairAt i q).1 (pairAt i q).2 (t + w)) s)) ∈ B}
        else B.indicator 1 oR)) =
        ∑ P ∈ oR.1.1.powersetCard 2, G w (oR.merge P (t + w - c)) +
          (i.choose 2 - j.choose 2) • G w oR := by
      intro w
      rw [Finset.sum_congr rfl (hstep w)]
      have := sum_forestObs_restrictLineages_mergeLineages hg c hL (t + w) (G w)
      rw [hi] at this
      exact this
    simp_rw [hsum]
    by_cases hj1 : j ≤ 1
    · -- at most one marked lineage: nothing happens to the marked forest
      have hK : ∀ t' top', kingmanLaw t' top' oR = Measure.dirac oR := fun t' top' =>
        kingmanLaw_of_card_le_one hRo (by omega) t' top'
      have hpc : oR.1.1.powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.2 (by omega)
      have hG : ∀ w, G w oR = B.indicator 1 oR := by
        intro w
        simp only [G, hK, Measure.dirac_apply' _ hB, ite_self]
      have hj0 : j.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hr0 : (i.choose 2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      simp only [hpc, Finset.sum_empty, zero_add, hG, hj0, Nat.sub_zero, nsmul_eq_mul]
      rw [hK, Measure.dirac_apply' _ hB]
      have := isProbabilityMeasure_expMeasure (coalescenceRate_pos (i - 2))
      have hrate : coalescenceRate i = coalescenceRate (i - 2 + 2) := by congr 1; omega
      simp_rw [mul_comm (i.choose 2 : ℝ≥0∞), ENNReal.mul_div_cancel_right hr0
        (ENNReal.natCast_ne_top _)]
      rw [lintegral_const, hrate, measure_univ, mul_one]
    · -- at least two marked lineages: thinning of the exponential laws
      have hj2 : 2 ≤ j := by omega
      have ha : 0 < j.choose 2 := Nat.choose_pos hj2
      have har : j.choose 2 ≤ i.choose 2 := Nat.choose_le_choose 2 hji
      have hr0 : (i.choose 2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have ha0 : (j.choose 2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
      rw [kingmanLaw_eq_bind hRo (by omega), Measure.bind_apply hB
        (measurable_kingmanStep _ _ _).aemeasurable, hcard]
      have hφ := measurable_kingmanStep_apply (t - c) (shiftTop top c) oR hB
      rw [show coalescenceRate j = ((j.choose 2 : ℕ) : ℝ) from rfl,
        lintegral_expMeasure_natCast_eq_mix ha har hφ,
        show ((i.choose 2 : ℕ) : ℝ) = coalescenceRate i from rfl]
      have := isProbabilityMeasure_expMeasure (r := ((j.choose 2 : ℕ) : ℝ)) (by exact_mod_cast ha)
      refine lintegral_congr fun w => ?_
      congr 1
      have hgo : (((t - c + w : ℝ) : WithTop ℝ) < shiftTop top c) ↔
          ((t + w : ℝ) : WithTop ℝ) < top := by
        rw [show t - c + w = t + w - c by ring, coe_sub_lt_shiftTop_iff]
      rw [kingmanStep_apply _ _ _ _ hB, nsmul_eq_mul, hcard]
      by_cases h : ((t + w : ℝ) : WithTop ℝ) < top
      · -- the next coalescence comes before the top
        have hint : ∫⁻ w', kingmanStep (t - c) (shiftTop top c) oR (w + w') B
            ∂expMeasure ((j.choose 2 : ℕ) : ℝ) = kingmanLaw (t + w - c) (shiftTop top c) oR B := by
          rw [kingmanLaw_eq_bind hRo (by omega), Measure.bind_apply hB
            (measurable_kingmanStep _ _ _).aemeasurable, hcard]
          refine lintegral_congr fun w' => ?_
          rw [show t + w - c = (t - c) + w by ring, kingmanStep_add]
        rw [ite_eq_left (hgo.2 h), hint, ← mul_assoc, ENNReal.mul_inv_cancel ha0
          (ENNReal.natCast_ne_top _), one_mul, show t - c + w = t + w - c by ring]
        simp only [G, ite_eq_left h]
      · -- the marked forest leaves the population unchanged
        have hy : ∀ w', 0 ≤ w' → kingmanStep (t - c) (shiftTop top c) oR (w + w') B =
            B.indicator 1 oR := by
          intro w' hw'
          rw [kingmanStep_apply _ _ _ _ hB, ite_eq_right]
          rw [show t - c + (w + w') = t + (w + w') - c by ring, coe_sub_lt_shiftTop_iff, not_lt]
          rw [not_lt] at h
          exact h.trans (WithTop.coe_le_coe.2 (by linarith))
        have hint : ∫⁻ w', kingmanStep (t - c) (shiftTop top c) oR (w + w') B
            ∂expMeasure ((j.choose 2 : ℕ) : ℝ) = B.indicator 1 oR := by
          rw [lintegral_congr_ae (by
            filter_upwards [ae_nonneg_expMeasure ((j.choose 2 : ℕ) : ℝ)] with w' hw'
            exact hy w' hw'), lintegral_const, measure_univ, mul_one]
        rw [ite_eq_right (fun h' => h (hgo.1 h')), hint]
        simp only [G, ite_eq_right h, Finset.sum_const, Finset.card_powersetCard, hcard,
          nsmul_eq_mul]

/-- **Two populations one above the other**: Kingman's coalescent run from `a` to `b`, then, on
the forest it leaves, from `b` to `c'`, is Kingman's coalescent run from `a` to `c'`. The proof is
by induction on the number of trees: the first coalescence comes before `b`, or else, by
memorylessness, the time to it from `b` is again exponential. -/
theorem lintegral_kingmanLaw_kingmanLaw :
    ∀ (m : ℕ) {o : ForestObs Y}, o.Realizable → o.1.1.card = m → ∀ (a b : ℝ)
      (c' : WithTop ℝ), a ≤ b → (b : WithTop ℝ) ≤ c' → ∀ {B : Set (ForestObs Y)},
      MeasurableSet B →
      ∫⁻ o', kingmanLaw b c' o' B ∂kingmanLaw a b o = kingmanLaw a c' o B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro o ho hm a b c' hab hbc B hB
  have hf : Measurable fun o' => kingmanLaw b c' o' B :=
    Measurable.kingmanLaw_apply measurable_const measurable_id c' hB
  by_cases hm1 : m ≤ 1
  · rw [kingmanLaw_of_card_le_one ho (by omega), lintegral_dirac' _ hf,
      kingmanLaw_of_card_le_one ho (by omega), kingmanLaw_of_card_le_one ho (by omega)]
  · have hm2 : 2 ≤ o.1.1.card := by omega
    have hr := coalescenceRate_pos (o.1.1.card - 2)
    rw [show o.1.1.card - 2 + 2 = o.1.1.card by omega] at hr
    set r := coalescenceRate o.1.1.card with hr_def
    have := isProbabilityMeasure_expMeasure hr
    rw [kingmanLaw_eq_bind ho hm2 a, Measure.lintegral_bind
      (measurable_kingmanStep _ _ _).aemeasurable hf.aemeasurable,
      kingmanLaw_eq_bind ho hm2 a,
      Measure.bind_apply hB (measurable_kingmanStep _ _ _).aemeasurable]
    set x := b - a with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hFL : Measurable fun w => ∫⁻ o', kingmanLaw b c' o' B ∂kingmanStep a b o w :=
      (Measure.measurable_lintegral hf).comp (measurable_kingmanStep _ _ _)
    have hFR := measurable_kingmanStep_apply a c' o hB
    have hsplit : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ w, F w ∂expMeasure r =
        ∫⁻ w, (Set.Iio x).indicator F w ∂expMeasure r +
          ∫⁻ w, (Set.Ici x).indicator F w ∂expMeasure r := by
      intro F hF
      rw [← lintegral_add_left (hF.indicator measurableSet_Iio), ← Set.compl_Iio]
      refine lintegral_congr fun w => ?_
      rw [← Pi.add_apply, Set.indicator_self_add_compl]
    rw [hsplit _ hFL, hsplit _ hFR]
    congr 1
    · -- the first coalescence comes before `b`
      refine lintegral_congr fun w => ?_
      by_cases hw : w < x
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        have hgo : ((a + w : ℝ) : WithTop ℝ) < (b : WithTop ℝ) := by
          rw [WithTop.coe_lt_coe]
          linarith
        have hgo' : ((a + w : ℝ) : WithTop ℝ) < c' := hgo.trans_le hbc
        rw [kingmanStep_apply _ _ _ _ hB, kingmanStep, ite_eq_left hgo, ite_eq_left hgo',
          lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun P hP => ?_
        exact ih _ (by have := ho.card_merge hP (a + w); omega) (ho.merge hP (a + w)) rfl
          (a + w) b c' (by linarith) hbc hB
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
    · -- otherwise, by memorylessness, the time to the first coalescence from `b`
      have hL : ∀ w ∈ Set.Ici x, ∫⁻ o', kingmanLaw b c' o' B ∂kingmanStep a b o w =
          kingmanLaw b c' o B := by
        intro w hw
        have hgo : ¬ ((a + w : ℝ) : WithTop ℝ) < (b : WithTop ℝ) := by
          rw [WithTop.coe_lt_coe, not_lt]
          rw [Set.mem_Ici] at hw
          linarith
        rw [kingmanStep, ite_eq_right hgo, lintegral_dirac' _ hf]
      have hLc : ∀ w, (Set.Ici x).indicator
          (fun w => ∫⁻ o', kingmanLaw b c' o' B ∂kingmanStep a b o w) w =
          (Set.Ici x).indicator (fun _ => kingmanLaw b c' o B) w := by
        intro w
        by_cases hw : w ∈ Set.Ici x
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, hL w hw]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
      have hμ : expMeasure r (Set.Ici x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
        rw [← ofReal_measureReal, expMeasure_real_Ici hr hx0]
      rw [lintegral_congr hLc, lintegral_indicator_const measurableSet_Ici,
        lintegral_indicator_Ici_expMeasure hr hx0 hFR, hμ, mul_comm]
      congr 1
      rw [kingmanLaw_eq_bind ho hm2 b, Measure.bind_apply hB
        (measurable_kingmanStep _ _ _).aemeasurable]
      refine lintegral_congr fun w => ?_
      rw [← kingmanStep_add, hx, add_sub_cancel]

/-- `kingmanLaw t top` is a measurable function of the forest. -/
theorem measurable_kingmanLaw (t : ℝ) (top : WithTop ℝ) :
    Measurable (kingmanLaw (Y := Y) t top) :=
  Measure.measurable_of_measurable_coe _ fun _ hB =>
    Measurable.kingmanLaw_apply measurable_const measurable_id top hB

/-- **A population fed by independent lineages**: when the sources `Z` of a population are
independent of the lineages `Lin` entering it, the forest of the marked lineages leaving it has the
law of the forest of the marked lineages entering it, followed by Kingman's coalescent on the
marked lineages (`popLaw_map_restrictLineages_popRun`). -/
theorem map_forestObs_restrictLineages_popRun {Ω X : Type*} [MeasurableSpace Ω] [DecidableEq X]
    [Fintype X] [Nonempty X] {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → PopSources N} {W : Ω → Ω} (hZ : Measurable Z) (hW : Measurable W)
    (hind : IndepFun Z W μ) (hlaw : μ.map Z = popLaw N) {Lin : Ω → List (TimedTree X)}
    (hLin : GoodForest Lin) (hLW : ∀ ω, Lin (W ω) = Lin ω) (hvalid : ∀ ω, ValidForest (Lin ω))
    (hlen : ∀ ω, (Lin ω).length ≤ N + 1) {g : X → Option Y}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) (top : WithTop ℝ) (t : ℝ) :
    μ.map (fun ω => forestObs (restrictLineages g c (popRun top t (Lin ω) (Z ω)))) =
      (μ.map fun ω => forestObs (restrictLineages g c (Lin ω))).bind
        (kingmanLaw (t - c) (shiftTop top c)) := by
  have hΨ : Measurable fun p : PopSources N × Ω =>
      forestObs (restrictLineages g c (popRun top t (Lin p.2) p.1)) :=
    GoodForest.measurable_forestObs_restrictLineages (GoodForest.popRun measurable_fst top
      (Classical.arbitrary X) measurable_const
      ⟨fun ts => measurable_snd (hLin.tree ts), fun i C => (hLin.height i C).comp measurable_snd⟩)
      g c
  have hF : Measurable fun ω => forestObs (restrictLineages g c (Lin ω)) :=
    hLin.measurable_forestObs_restrictLineages g c
  have hFZ : Measurable fun ω => forestObs (restrictLineages g c (popRun top t (Lin ω) (Z ω))) :=
    hΨ.comp (hZ.prodMk measurable_id)
  ext B hB
  rw [Measure.map_apply hFZ hB, Measure.bind_apply hB (measurable_kingmanLaw _ _).aemeasurable,
    lintegral_map (f := fun o => kingmanLaw (t - c) (shiftTop top c) o B)
      (Measurable.kingmanLaw_apply measurable_const measurable_id _ hB) hF]
  have key := measure_setOf_eq_lintegral_of_indepFun' (μ := μ) hZ hW hind
    (Ψ := fun p => forestObs (restrictLineages g c (popRun top t (Lin p.2) p.1))) hΨ
    (fun z ω => by simp only [hLW]) hB
  simp only at key
  rw [show (fun ω => forestObs (restrictLineages g c (popRun top t (Lin ω) (Z ω)))) ⁻¹' B =
    {ω | forestObs (restrictLineages g c (popRun top t (Lin ω) (Z ω))) ∈ B} from rfl, key, hlaw]
  refine lintegral_congr fun ω => ?_
  have hc := popLaw_map_restrictLineages_popRun (N := N) hg c top _ t rfl (hvalid ω) (hlen ω)
  have hmω : Measurable fun s => forestObs (restrictLineages g c (popRun top t (Lin ω) s)) :=
    hΨ.comp (measurable_id.prodMk measurable_const)
  rw [← hc, Measure.map_apply hmω hB]
  rfl

/-- The forest of the lineages that `decodeForest` builds on the observation `o`. -/
def normForest (o : ForestObs Y) : ForestObs Y := forestObs (decodeForest o)

omit [Fintype Y] [Nonempty Y] in
/-- The forest of a decoded observation is realizable. -/
theorem realizable_normForest (o : ForestObs Y) : (normForest o).Realizable :=
  ⟨_, validForest_decodeForest o, rfl⟩

/-- `kingmanLaw` is the same on an observation and on the forest decoded from it. -/
theorem kingmanLaw_normForest (t : ℝ) (top : WithTop ℝ) (o : ForestObs Y) :
    kingmanLaw t top (normForest o) = kingmanLaw t top o := by
  rw [normForest, kingmanLaw_forestObs (validForest_decodeForest o)]
  rfl

/-- **Two populations one above the other**, as an identity of measures on any forest. -/
theorem kingmanLaw_bind_kingmanLaw (o : ForestObs Y) {a b : ℝ} (hab : a ≤ b)
    {c' : WithTop ℝ} (hbc : (b : WithTop ℝ) ≤ c') :
    (kingmanLaw a b o).bind (kingmanLaw b c') = kingmanLaw a c' o := by
  ext B hB
  rw [Measure.bind_apply hB (measurable_kingmanLaw _ _).aemeasurable,
    ← kingmanLaw_normForest a b o, ← kingmanLaw_normForest a c' o]
  exact lintegral_kingmanLaw_kingmanLaw _ (realizable_normForest o) rfl a b c' hab hbc hB

/-- Measuring heights from `c` lowers a finite top by `c`. -/
theorem shiftTop_coe (x c : ℝ) : shiftTop (x : WithTop ℝ) c = ((x - c : ℝ) : WithTop ℝ) := rfl

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **A population fed by the other populations**: under independent sources for the populations
indexed by `ι`, when the lineages entering the population `P` do not depend on its sources, the
marked forest leaving it is the marked forest entering it followed by `kingmanLaw`. -/
theorem pi_map_forestObs_restrictLineages_popRun {X : Type*} [DecidableEq X] [Fintype X]
    [Nonempty X] (P : ι) {Lin : (ι → PopSources N) → List (TimedTree X)} (hLin : GoodForest Lin)
    (hLW : ∀ η d, Lin (Function.update η P d) = Lin η) (hvalid : ∀ η, ValidForest (Lin η))
    (hlen : ∀ η, (Lin η).length ≤ N + 1) {g : X → Option Y}
    (hg : ∀ x x' y, g x = some y → g x' = some y → x = x') (c : ℝ) (top : WithTop ℝ) (t : ℝ) :
    (Measure.pi fun _ : ι => popLaw N).map
        (fun η => forestObs (restrictLineages g c (popRun top t (Lin η) (η P)))) =
      ((Measure.pi fun _ : ι => popLaw N).map fun η =>
        forestObs (restrictLineages g c (Lin η))).bind
        (kingmanLaw (t - c) (shiftTop top c)) :=
  map_forestObs_restrictLineages_popRun (measurable_pi_apply P) measurable_update_left
    (indepFun_eval_update P fun _ => (0, 0)) (measurePreserving_eval _ P).map_eq hLin
    (fun η => hLW η _) hvalid hlen hg c top t

/-- Measuring heights from `0` keeps the top. -/
theorem shiftTop_zero (top : WithTop ℝ) : shiftTop top 0 = top := by
  cases top <;> simp [shiftTop]

/-- `pi_map_forestObs_restrictLineages_popRun` with every taxon marked. -/
theorem pi_map_forestObs_popRun (P : ι) {Lin : (ι → PopSources N) → List (TimedTree Y)}
    (hLin : GoodForest Lin) (hLW : ∀ η d, Lin (Function.update η P d) = Lin η)
    (hvalid : ∀ η, ValidForest (Lin η)) (hlen : ∀ η, (Lin η).length ≤ N + 1) (top : WithTop ℝ)
    (t : ℝ) :
    (Measure.pi fun _ : ι => popLaw N).map (fun η => forestObs (popRun top t (Lin η) (η P))) =
      ((Measure.pi fun _ : ι => popLaw N).map fun η => forestObs (Lin η)).bind
        (kingmanLaw t top) := by
  have h := pi_map_forestObs_restrictLineages_popRun P hLin hLW hvalid hlen
    (g := (some : Y → Option Y)) (fun x x' y hx hx' => by simp_all) 0 top t
  simp only [(forestObs_restrictLineages_some _).1, sub_zero, shiftTop_zero] at h
  exact h

omit [Nonempty Y] in
/-- **Independent forests**: the union of two forests that depend on disjoint sets of
populations has the law of the union of independent forests. -/
theorem pi_map_union {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (ν i)] {F₁ F₂ : (∀ i, α i) → ForestObs Y}
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) {S T : Finset ι} (hST : Disjoint S T)
    (hS : ∀ x y, (∀ i ∈ S, x i = y i) → F₁ x = F₁ y)
    (hT : ∀ x y, (∀ i ∈ T, x i = y i) → F₂ x = F₂ y) :
    (Measure.pi ν).map (fun x => (F₁ x).union (F₂ x)) =
      (((Measure.pi ν).map F₁).prod ((Measure.pi ν).map F₂)).map fun p => p.1.union p.2 := by
  have hind := indepFun_of_dependsOn (ν := ν) h₁ h₂ hST hS hT
  rw [← (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).1 hind,
    Measure.map_map measurable_forestObs_union (h₁.prodMk h₂)]
  rfl

end Pi

end Kingman

end Phylogenetics
