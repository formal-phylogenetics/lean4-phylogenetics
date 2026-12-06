module

public import Phylogenetics.Coalescent.Tavare
public import Phylogenetics.ForMathlib.Probability.Distributions.Exponential

/-!
# The pure death process, read from its exponential waiting times

The number of lineages in Kingman's coalescent is the pure death process with rate `C(k, 2)` from
`k` lineages; `Phylogenetics.deathProb k j ℓ` is the probability that `k` lineages are reduced to
`j` within the time `ℓ`. Its first step: the `k` lineages wait an exponential time `w` of rate
`C(k, 2)`, and if `w < ℓ`, the `k - 1` lineages left are reduced to `j` within the time `ℓ - w`.
For `j < k`,

`g_kj(ℓ) = ∫₀^ℓ c e^{-cw} g_{k-1,j}(ℓ - w) dw`, `c = C(k, 2)`.

The proof computes both sides with Tavaré's formula (`Phylogenetics.deathProb_eq_tavare`; Tavaré
1984).

[S. Tavaré, *Line-of-descent and genealogical processes, and their applications in population
genetics models*, Theoret. Population Biol. 26 (1984) 119–164]

## Main results

* `continuous_deathProb`: `deathProb k j` is continuous in the time.
* `intervalIntegral_deathProb`: the first step of the death process, as an integral on `[0, ℓ]`.
* `lintegral_deathProb_expMeasure`: the same against the exponential law of rate `C(k, 2)`.
-/

@[expose] public noncomputable section

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phylogenetics

/-- `deathProb k j` is continuous in the time. -/
theorem continuous_deathProb (k j : ℕ) : Continuous (deathProb k j) := by
  rcases Nat.lt_or_ge k j with h | h
  · have e : deathProb k j = fun _ => 0 := funext fun t => deathProb_eq_zero_of_lt h t
    rw [e]
    exact continuous_const
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : deathProb 0 0 = fun t => exp (-((((0 : ℕ).choose 2 : ℕ) : ℝ) * t)) :=
        funext fun t => deathProb_self 0 t
      rw [e]
      fun_prop
    · have e : deathProb k 0 = fun _ => 0 := funext fun t => deathProb_zero_right hk t
      rw [e]
      exact continuous_const
  · have e : deathProb k j = fun t =>
        ∑ i ∈ Icc j k, exp (-(((i.choose 2 : ℕ) : ℝ) * t)) * tavareCoeff k j i :=
      funext fun t => deathProb_eq_tavare k j hj h t
    rw [e]
    exact continuous_finsetSum _ fun i _ => by fun_prop

/-- **The first step of the pure death process**: for `j < k` and `c = C(k, 2)`,
`∫₀^ℓ c e^{-cw} g_{k-1,j}(ℓ - w) dw = g_kj(ℓ)`. -/
theorem intervalIntegral_deathProb {k j : ℕ} (hk : 2 ≤ k) (hjk : j < k) (ℓ : ℝ) :
    ∫ w in (0 : ℝ)..ℓ, ((k.choose 2 : ℕ) : ℝ) * exp (-(((k.choose 2 : ℕ) : ℝ) * w)) *
      deathProb (k - 1) j (ℓ - w) = deathProb k j ℓ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [deathProb_zero_right (by omega : 1 ≤ k - 1), deathProb_zero_right (by omega : 1 ≤ k),
      mul_zero, intervalIntegral.integral_zero]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hjm : j ≤ m := by omega
  have hm : 1 ≤ m := by omega
  set c : ℝ := (((m + 1).choose 2 : ℕ) : ℝ) with hc
  -- the exponential of rate `c_i - c`, with `c_i = C(i, 2)`
  set e : ℕ → ℝ → ℝ := fun i w =>
    exp ((((i.choose 2 : ℕ) : ℝ) - c) * w - ((i.choose 2 : ℕ) : ℝ) * ℓ) with he
  have hint : ∀ w, c * exp (-(c * w)) * deathProb m j (ℓ - w) =
      ∑ i ∈ Icc j m, c * tavareCoeff m j i * e i w := by
    intro w
    rw [deathProb_eq_tavare m j hj hjm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [he]
    rw [show (((i.choose 2 : ℕ) : ℝ) - c) * w - ((i.choose 2 : ℕ) : ℝ) * ℓ =
      -(c * w) + -(((i.choose 2 : ℕ) : ℝ) * (ℓ - w)) by ring, exp_add]
    ring
  -- an antiderivative, by `c a_{m,j,i} = (c - c_i) a_{m+1,j,i}`
  set Φ : ℝ → ℝ := fun w => -∑ i ∈ Icc j m, tavareCoeff (m + 1) j i * e i w with hΦ
  have hderiv : ∀ w, HasDerivAt Φ (∑ i ∈ Icc j m, c * tavareCoeff m j i * e i w) w := by
    intro w
    have h1 : ∀ i ∈ Icc j m, HasDerivAt (fun w => tavareCoeff (m + 1) j i * e i w)
        (tavareCoeff (m + 1) j i * (e i w * (((i.choose 2 : ℕ) : ℝ) - c))) w := by
      intro i _
      refine HasDerivAt.const_mul _ ?_
      have h := (((hasDerivAt_id w).const_mul (((i.choose 2 : ℕ) : ℝ) - c)).sub_const
        (((i.choose 2 : ℕ) : ℝ) * ℓ)).exp
      simp only [id, mul_one] at h
      exact h
    have h2 := (HasDerivAt.fun_sum h1).neg
    refine h2.congr_deriv ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hp := tavareCoeff_pred (i := m) (j := j) (k := i) hm
    rw [← hc] at hp
    linear_combination (-(e i w)) * hp
  have hcont : Continuous fun w => ∑ i ∈ Icc j m, c * tavareCoeff m j i * e i w := by
    simp only [he]
    exact continuous_finsetSum _ fun i _ => by fun_prop
  rw [intervalIntegral.integral_congr (fun w _ => hint w),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
      (hcont.intervalIntegrable 0 ℓ)]
  -- the values of the antiderivative at `ℓ` and at `0`
  have heℓ : ∀ i, e i ℓ = exp (-(c * ℓ)) := fun i => by
    simp only [he]
    congr 1
    ring
  have he0 : ∀ i, e i 0 = exp (-(((i.choose 2 : ℕ) : ℝ) * ℓ)) := fun i => by
    simp only [he]
    congr 1
    ring
  have hz := sum_tavareCoeff_eq_zero hj (by omega : j < m + 1)
  rw [sum_Icc_succ_top (by omega : j ≤ m + 1)] at hz
  simp only [hΦ, heℓ, he0]
  rw [deathProb_eq_tavare (m + 1) j hj (by omega), sum_Icc_succ_top (by omega : j ≤ m + 1), ← hc,
    ← sum_mul]
  have hs : ∑ i ∈ Icc j m, tavareCoeff (m + 1) j i * exp (-(((i.choose 2 : ℕ) : ℝ) * ℓ)) =
      ∑ i ∈ Icc j m, exp (-(((i.choose 2 : ℕ) : ℝ) * ℓ)) * tavareCoeff (m + 1) j i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  linear_combination (-exp (-(c * ℓ))) * hz

/-- **The first step of the pure death process, against the exponential law**: for `j < k` and
`ℓ ≥ 0`, the probability that `k` lineages are reduced to `j` within the time `ℓ` is the
expectation, over the first waiting time `w`, exponential with rate `C(k, 2)`, of the probability
that `k - 1` lineages are reduced to `j` within the time `ℓ - w`, when `w < ℓ`. -/
theorem lintegral_deathProb_expMeasure {k j : ℕ} (hk : 2 ≤ k) (hjk : j < k) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    ∫⁻ w in Set.Iio ℓ, ENNReal.ofReal (deathProb (k - 1) j (ℓ - w))
      ∂expMeasure ((k.choose 2 : ℕ) : ℝ) = ENNReal.ofReal (deathProb k j ℓ) := by
  set c : ℝ := ((k.choose 2 : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by
    rw [hc]
    exact_mod_cast Nat.choose_pos hk
  set f : ℝ → ℝ := fun w => c * exp (-(c * w)) * deathProb (k - 1) j (ℓ - w) with hf
  have hfc : Continuous f :=
    (by fun_prop : Continuous fun w : ℝ => c * exp (-(c * w))).mul
      ((continuous_deathProb _ _).comp (continuous_const.sub continuous_id))
  rw [← lintegral_indicator measurableSet_Iio, lintegral_expMeasure]
  have h1 : Set.EqOn (fun w => ENNReal.ofReal (c * exp (-(c * w))) *
      (Set.Iio ℓ).indicator (fun w => ENNReal.ofReal (deathProb (k - 1) j (ℓ - w))) w)
      ((Set.Iio ℓ).indicator fun w => ENNReal.ofReal (f w)) (Set.Ioi 0) := by
    intro w _
    dsimp only
    by_cases hwℓ : w ∈ Set.Iio ℓ
    · rw [Set.indicator_of_mem hwℓ, Set.indicator_of_mem hwℓ, ← ENNReal.ofReal_mul (by positivity)]
    · rw [Set.indicator_of_notMem hwℓ, Set.indicator_of_notMem hwℓ, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hℓ]
    exact congrArg ENNReal.ofReal (intervalIntegral_deathProb hk hjk ℓ)
  · exact hfc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_
    exact mul_nonneg (by positivity) (deathProb_nonneg _ _ (by linarith [hw.2]))

end Phylogenetics
