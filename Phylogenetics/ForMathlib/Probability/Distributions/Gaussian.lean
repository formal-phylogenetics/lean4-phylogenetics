module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The standard Gaussian: its density, an integral of its tail, and the Mills bound

## Main results

* `integral_Ioi_mul_exp_neg_sq_div_two`: `∫_a^∞ r e^{-r²/2} dr = e^{-a²/2}` for `a ≥ 0`.
* `ProbabilityTheory.gaussianPDFReal_zero_one`: the standard Gaussian density is
  `x ↦ e^{-x²/2} / √(2π)`; `ProbabilityTheory.hasDerivAt_gaussianPDFReal`,
  `ProbabilityTheory.tendsto_gaussianPDFReal_atTop`: its derivative is `-x φ(x)`, and it tends to
  `0` at infinity.
* `ProbabilityTheory.gaussianReal_real_eq_setIntegral`: the standard Gaussian law of a set is the
  integral of the density over it.
* `ProbabilityTheory.gaussianReal_real_Ioi_le_div`, `ProbabilityTheory.one_sub_cdf_gaussian_le_pdf_div`:
  the upper Mills ratio bound `P(Z > x) ≤ φ(x) / x` for `x > 0`, for the law and for its
  distribution function.

## Sources

From the repositories of the collection, <https://github.com/formal-phylogenetics>:
lean4-phylo-network (`PhyloNetwork/ForMathlib/Probability/GaussianTail.lean`, where
`integral_Ioi_mul_exp`, `gaussianPDFReal_zero_one` and `real_eq_setIntegral` are private) and
lean4-wastral (`Wastral/External/BerryEsseen/IndicatorSolution.lean`:
`External.BerryEsseen.integral_t_mul_exp_neg_half_sq_Ioi`, `φ_eq`, `one_sub_Φ_le_φ_div`,
`External.BerryEsseen.one_sub_cdf_gaussian_le_pdf_div`).
-/

@[expose] public noncomputable section

open MeasureTheory Real Set Filter Topology

/-- `∫_a^∞ r e^{-r²/2} dr = e^{-a²/2}` for `a ≥ 0`. -/
theorem integral_Ioi_mul_exp_neg_sq_div_two {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Ioi a, r * exp (-r ^ 2 / 2) = exp (-a ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun r : ℝ => -exp (-r ^ 2 / 2)) (x * exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 := (h1.exp).neg
    convert h2 using 1
    ring
  have hpos : ∀ x ∈ Ioi a, 0 ≤ x * exp (-x ^ 2 / 2) := fun x hx =>
    mul_nonneg (ha.trans (le_of_lt hx)) (exp_pos _).le
  have hlim : Tendsto (fun r : ℝ => -exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -r ^ 2 / 2) atTop atBot := by
      have : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num)
      refine (tendsto_neg_atTop_atBot.comp this).congr fun r => ?_
      simp only [Function.comp]
      ring
    simpa using (tendsto_exp_atBot.comp h1).neg
  have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [this]
  ring

namespace ProbabilityTheory

/-- The standard Gaussian density. -/
theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]

/-- The standard Gaussian law of a set is the integral of the density over it. -/
theorem gaussianReal_real_eq_setIntegral (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ z in s, gaussianPDFReal 0 1 z := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

/-- The derivative of the standard Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    convert this using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
  have hfun : gaussianPDFReal 0 1 = fun r : ℝ => (√(2 * π))⁻¹ * exp (-r ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one
  rw [hfun]
  convert h2 using 1
  ring

/-- The standard Gaussian density tends to `0` at infinity. -/
theorem tendsto_gaussianPDFReal_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => -r ^ 2 / 2) atTop atBot := by
    have : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun r => ?_
    simp only [Function.comp]
    ring
  have h2 := (tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun r => (gaussianPDFReal_zero_one r).symm

/-- **The upper Mills ratio bound**: `P(Z > x) ≤ φ(x) / x`, for `x > 0`. -/
theorem gaussianReal_real_Ioi_le_div {x : ℝ} (hx : 0 < x) :
    (gaussianReal 0 1).real (Ioi x) ≤ gaussianPDFReal 0 1 x / x := by
  set g' : ℝ → ℝ := fun z => z * gaussianPDFReal 0 1 z / x with hg'
  have hderiv : ∀ z ∈ Ici x, HasDerivAt (fun r => -(gaussianPDFReal 0 1 r / x)) (g' z) z := by
    intro z _
    convert ((hasDerivAt_gaussianPDFReal z).div_const x).neg using 1
    simp only [hg']
    ring
  have hpos : ∀ z ∈ Ioi x, 0 ≤ g' z := fun z hz =>
    div_nonneg (mul_nonneg (hx.le.trans (le_of_lt hz)) (gaussianPDFReal_nonneg _ _ _)) hx.le
  have hlim : Tendsto (fun r => -(gaussianPDFReal 0 1 r / x)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atTop.div_const x).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  have hint' := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  rw [gaussianReal_real_eq_setIntegral]
  calc ∫ z in Ioi x, gaussianPDFReal 0 1 z ≤ ∫ z in Ioi x, g' z := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn hint'
          measurableSet_Ioi fun z hz => ?_
        have hzx : 1 ≤ z / x := (one_le_div hx).2 (le_of_lt hz)
        have hφ := gaussianPDFReal_nonneg 0 1 z
        simp only [hg']
        have : z * gaussianPDFReal 0 1 z / x = z / x * gaussianPDFReal 0 1 z := by ring
        rw [this]
        nlinarith
    _ = gaussianPDFReal 0 1 x / x := by
        rw [hint]
        ring

/-- **The upper Mills ratio bound**, for the distribution function `Φ` of the standard Gaussian:
`1 - Φ(x) ≤ φ(x) / x` for `x > 0`. -/
theorem one_sub_cdf_gaussian_le_pdf_div {x : ℝ} (hx : 0 < x) :
    1 - cdf (gaussianReal 0 1) x ≤ gaussianPDFReal 0 1 x / x := by
  have h : 1 - cdf (gaussianReal 0 1) x = (gaussianReal 0 1).real (Ioi x) := by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h]
  exact gaussianReal_real_Ioi_le_div hx

end ProbabilityTheory
