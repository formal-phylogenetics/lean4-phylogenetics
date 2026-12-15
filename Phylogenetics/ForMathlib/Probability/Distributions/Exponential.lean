module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exponential distribution: tails, memorylessness and thinning

For a rate `r > 0`, the exponential law `expMeasure r` lives on `[0, ∞)`, gives the intervals
`(-∞, x]` and `(-∞, x)` the mass `1 - e^{-rx}` and the intervals `[x, ∞)` and `(x, ∞)` the mass
`e^{-rx}` (`x ≥ 0`), and integrates a function `g` as `∫₀^∞ g(x) r e^{-rx} dx`; in particular
`E[e^{-cE}] = r / (r + c)`. For independent exponential times `E`, `E'` of rates `r ≠ s`,
`P(E < y ≤ E + E') = r / (r - s) (e^{-sy} - e^{-ry})`.

## Main results

* `ProbabilityTheory.expMeasure_real_Ici`, `expMeasure_real_Iic` and the other tails;
  `ProbabilityTheory.lintegral_expMeasure`, `integral_expMeasure`: integrals against the density.
* `ProbabilityTheory.expMeasure_restrict_Ici`, `lintegral_indicator_Ici_expMeasure`:
  memorylessness. On `[x, ∞)`, `x ≥ 0`, the exponential law of rate `r > 0` is `e^{-rx}` times its
  translate by `x`.
* `ProbabilityTheory.expMeasure_eq_mix`, `lintegral_expMeasure_eq_mix`,
  `lintegral_expMeasure_natCast_eq_mix`: thinning. For rates `0 < a < r`, the exponential law of
  rate `a` is the mixture, with weights `a / r` and `1 - a / r`, of the exponential law of rate `r`
  and of the law of the sum of independent exponential times of rates `r` and `a`. In Kingman's
  coalescent, when `C(j, 2)` of the `C(i, 2)` pairs of `i` lineages are marked, the next
  coalescence comes after an exponential time of rate `r = C(i, 2)` and merges a marked pair with
  probability `a / r`, `a = C(j, 2)`; otherwise the time until a marked pair merges starts again.
* `ProbabilityTheory.integral_expMeasure_ite_le`: memorylessness for integrals,
  `E[1{t ≤ E} φ(E)] = e^{-rt} E[φ(t + E)]`; `ProbabilityTheory.integrable_exp_neg_mul_expMeasure`,
  `integral_expMeasure_ite_le_exp`, `integral_expMeasure_ite_lt_exp`: the integrals of `e^{-cE}` on
  the two sides of a time `f ≥ 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Real Set

open scoped ENNReal

namespace ProbabilityTheory

variable {r : ℝ}

/-- The exponential law is Lebesgue measure with the density `exponentialPDF r`. -/
theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

/-- The exponential law has no atoms. -/
instance instNullSingletonClassExpMeasure (r : ℝ) : NullSingletonClass (expMeasure r) := by
  rw [expMeasure_eq_withDensity]
  infer_instance

/-- The exponential law gives no mass to the negative reals. -/
theorem expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio fun x hx => exponentialPDF_of_neg hx

/-- An exponential time is nonnegative almost surely. -/
theorem ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  convert expMeasure_Iio_zero r using 2
  ext x
  simp

/-- An exponential time is positive almost surely. -/
theorem ae_pos_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 < x := by
  have h0 : ∀ᵐ x ∂expMeasure r, x ∈ ({0} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_nonneg_expMeasure r, h0] with x hx h0
  exact lt_of_le_of_ne hx (Ne.symm h0)

/-- `P(E ≤ x) = 1 - e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Iic (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Iic x) = 1 - exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]

/-- `P(E < x) = 1 - e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Iio (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Iio x) = 1 - exp (-(r * x)) := by
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def, expMeasure_real_Iic hr hx]

/-- `P(E > x) = e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Ioi (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Ioi x) = exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, expMeasure_real_Iic hr hx]
  ring

/-- `P(E ≥ x) = e^{-rx}` for an exponential time `E` of rate `r > 0` and `x ≥ 0`. -/
theorem expMeasure_real_Ici (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Ici x) = exp (-(r * x)) := by
  rw [measureReal_def, measure_congr Ioi_ae_eq_Ici.symm, ← measureReal_def,
    expMeasure_real_Ioi hr hx]

/-- The density of the exponential law is measurable. -/
theorem measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- The lower integral against the exponential law of rate `r` is the integral against its density
`r e^{-rx}` on `(0, ∞)`. -/
theorem lintegral_expMeasure (r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂expMeasure r = ∫⁻ x in Ioi 0, ENNReal.ofReal (r * exp (-(r * x))) * g x := by
  rw [expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp [indicator, hx, exponentialPDF_of_nonneg hx]
  · simp [indicator, hx, exponentialPDF_of_neg (not_le.1 hx)]

/-- The integral against the exponential law of rate `r > 0` is the integral against its density
`r e^{-rx}` on `(0, ∞)`: `E[g(E)] = ∫₀^∞ r e^{-rx} g(x) dx`. -/
theorem integral_expMeasure (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x, g x ∂expMeasure r = ∫ x in Ioi 0, r * exp (-(r * x)) * g x := by
  rw [expMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : 0 ≤ x
  · simp [indicator, hx, exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity :
      0 ≤ r * exp (-(r * x)))]
  · simp [indicator, hx, exponentialPDF_of_neg (not_le.1 hx)]

/-- The Laplace transform of the exponential law: `E[e^{-cE}] = r / (r + c)` for `r > 0` and
`r + c > 0`. -/
theorem integral_exp_neg_mul_expMeasure (hr : 0 < r) {c : ℝ} (hc : 0 < r + c) :
    ∫ x, exp (-(c * x)) ∂expMeasure r = r / (r + c) := by
  rw [integral_expMeasure hr]
  have h : ∀ x : ℝ, r * exp (-(r * x)) * exp (-(c * x)) = r * exp (-(r + c) * x) := by
    intro x
    rw [mul_assoc, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  field_simp

/-- For independent exponential times `E` and `E'` of rates `r ≠ s`, the first ends before `y ≥ 0`
and the second after it: `P(E < y ≤ E + E') = r / (r - s) (e^{-sy} - e^{-ry})`. -/
theorem expMeasure_prod_real_lt_le_add {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    {y : ℝ} (hy : 0 ≤ y) :
    ((expMeasure r).prod (expMeasure s)).real {p | p.1 < y ∧ y ≤ p.1 + p.2} =
      r / (r - s) * (exp (-(s * y)) - exp (-(r * y))) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have hT : MeasurableSet {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hsec : ∀ x, expMeasure s (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2}) =
      (Iio y).indicator (fun x => ENNReal.ofReal (exp (-(s * (y - x))))) x := by
    intro x
    by_cases hx : x < y
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} = Ici (y - x) := by
        ext v
        simp only [mem_preimage, mem_ofPred_eq, mem_Ici, hx, true_and]
        constructor <;> intro h <;> linarith
      rw [hpre, indicator_of_mem (show x ∈ Iio y from hx), ← ofReal_measureReal,
        expMeasure_real_Ici hs (by linarith)]
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} = ∅ := by
        ext v
        simp [hx]
      rw [hpre, measure_empty, indicator_of_notMem (show x ∉ Iio y from hx)]
  rw [measureReal_def, Measure.prod_apply hT]
  simp_rw [hsec]
  rw [lintegral_expMeasure]
  have hind : ∀ x, ENNReal.ofReal (r * exp (-(r * x))) *
      (Iio y).indicator (fun x => ENNReal.ofReal (exp (-(s * (y - x))))) x =
      (Iio y).indicator (fun x => ENNReal.ofReal (r * exp (-(s * y)) * exp ((s - r) * x))) x := by
    intro x
    by_cases hx : x < y
    · rw [indicator_of_mem (show x ∈ Iio y from hx), indicator_of_mem (show x ∈ Iio y from hx),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, mul_assoc, ← exp_add]
      congr 3
      ring
    · rw [indicator_of_notMem (show x ∉ Iio y from hx),
        indicator_of_notMem (show x ∉ Iio y from hx), mul_zero]
  simp_rw [hind]
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_const_mul]
    have hc : s - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrs)
    rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) hc, integral_exp, mul_zero,
      exp_zero, smul_eq_mul]
    rw [show -(r * y) = -(s * y) + (s - r) * y by ring, exp_add]
    field_simp
    ring
  · exact (continuous_const.mul (continuous_const.mul continuous_id).rexp).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun x => by positivity

/-- Two independent exponential times are almost surely nonnegative. -/
theorem ae_nonneg_prod_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ p ∂(expMeasure r).prod (expMeasure s), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  rw [ae_iff]
  refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) ?_ ?_
  · intro p hp
    simp only [mem_ofPred_eq, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, hp⟩
  · refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod] <;> simp [expMeasure_Iio_zero]

/-- An exponential time is at least `a ≤ 0` almost surely. -/
theorem expMeasure_real_Ici_of_nonpos {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a ≤ 0) :
    (expMeasure r).real (Ici a) = 1 := by
  have := isProbabilityMeasure_expMeasure hr
  have : Ici a =ᵐ[expMeasure r] (univ : Set ℝ) := by
    refine ae_eq_univ.2 (measure_mono_null (t := Iio 0) ?_ (expMeasure_Iio_zero r))
    intro x hx
    simp only [mem_compl_iff, mem_Ici, not_le] at hx
    exact lt_of_lt_of_le hx ha
  rw [measureReal_def, measure_congr this, measure_univ, ENNReal.toReal_one]

/-- **Memorylessness of the exponential law**: on `[x, ∞)`, `x ≥ 0`, the exponential law of rate
`r > 0` is `e^{-rx}` times its translate by `x`. -/
theorem expMeasure_restrict_Ici {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).restrict (Ici x) =
      ENNReal.ofReal (exp (-(r * x))) • (expMeasure r).map (x + ·) := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable fun w : ℝ => x + w := measurable_const_add x
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [Measure.restrict_apply measurableSet_Ici, smul_apply,
    Measure.map_apply hm measurableSet_Ici, smul_eq_mul, Ici_inter_Ici]
  have hpre : (fun w : ℝ => x + w) ⁻¹' Ici y = Ici (y - x) := by
    ext w
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal,
    expMeasure_real_Ici hr (le_max_of_le_right hx), ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  by_cases hyx : y ≤ x
  · rw [max_eq_right hyx, expMeasure_real_Ici_of_nonpos hr (by linarith), mul_one]
  · rw [max_eq_left (not_le.1 hyx).le, expMeasure_real_Ici hr (by linarith), ← exp_add]
    congr 1
    ring

/-- **Memorylessness of the exponential law**, for lower integrals:
`∫_{[x, ∞)} φ dExp(r) = e^{-rx} ∫ φ(x + ·) dExp(r)` for `x ≥ 0`. -/
theorem lintegral_indicator_Ici_expMeasure {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, (Ici x).indicator φ w ∂expMeasure r =
      ENNReal.ofReal (exp (-(r * x))) * ∫⁻ w, φ (x + w) ∂expMeasure r := by
  rw [lintegral_indicator measurableSet_Ici, expMeasure_restrict_Ici hr hx, lintegral_smul_measure,
    lintegral_map hφ (measurable_const_add x), smul_eq_mul]

/-- **Thinning of exponential laws**: for rates `0 < a < r`, the exponential law of rate `a` is
the mixture, with weights `a / r` and `1 - a / r`, of the exponential law of rate `r` and of the
law of the sum of independent exponential times of rates `r` and `a`. -/
theorem expMeasure_eq_mix {a r : ℝ} (ha : 0 < a) (har : a < r) :
    expMeasure a = ENNReal.ofReal (a / r) • expMeasure r +
      ENNReal.ofReal (1 - a / r) • ((expMeasure r).prod (expMeasure a)).map
        (fun p => p.1 + p.2) := by
  have hr : 0 < r := ha.trans har
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hr
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  have hw1 : 0 ≤ a / r := (div_pos ha hr).le
  have hw2 : 0 ≤ 1 - a / r := by
    rw [sub_nonneg, div_le_one hr]
    exact har.le
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [add_apply, smul_apply, smul_apply,
    Measure.map_apply hmeas measurableSet_Ici, smul_eq_mul, smul_eq_mul, ← ofReal_measureReal,
    ← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_mul hw2, ← ENNReal.ofReal_add (mul_nonneg hw1 measureReal_nonneg)
      (mul_nonneg hw2 measureReal_nonneg)]
  congr 1
  have hsum : ((expMeasure r).prod (expMeasure a)).real ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici y) =
      ((expMeasure r).prod (expMeasure a)).real ({p : ℝ × ℝ | y ≤ p.1} ∪
        {p | p.1 < y ∧ y ≤ p.1 + p.2}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_nonneg_prod_expMeasure hr ha] with p hp
    simp only [mem_preimage, mem_Ici, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : y ≤ p.1
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.1 h1, h⟩
    · rintro (h | ⟨-, h⟩)
      · linarith [hp.2]
      · exact h
  by_cases hy : y ≤ 0
  · rw [expMeasure_real_Ici_of_nonpos ha hy, expMeasure_real_Ici_of_nonpos hr hy]
    have : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici y =ᵐ[(expMeasure r).prod (expMeasure a)]
        (univ : Set (ℝ × ℝ)) := by
      filter_upwards [ae_nonneg_prod_expMeasure hr ha] with p hp
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      linarith [hp.1, hp.2]
    rw [measureReal_def, measure_congr this, measure_univ, ENNReal.toReal_one]
    ring
  · have hy' : 0 ≤ y := (not_le.1 hy).le
    have hT : MeasurableSet {p : ℝ × ℝ | p.1 < y ∧ y ≤ p.1 + p.2} :=
      (measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const hmeas)
    have hdisj : Disjoint {p : ℝ × ℝ | y ≤ p.1} {p | p.1 < y ∧ y ≤ p.1 + p.2} := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact absurd hp (not_le.2 hq.1)
    have hra : r - a ≠ 0 := sub_ne_zero.2 (ne_of_gt har)
    rw [hsum, measureReal_union hdisj hT,
      expMeasure_prod_real_lt_le_add hr ha (ne_of_gt har) hy', expMeasure_real_Ici ha hy',
      expMeasure_real_Ici hr hy']
    have : {p : ℝ × ℝ | y ≤ p.1} = Ici y ×ˢ univ := by ext p; simp
    rw [this, measureReal_prod_prod, expMeasure_real_Ici hr hy', probReal_univ]
    field_simp
    ring

/-- **Thinning of exponential laws**, for lower integrals: for rates `0 < a < r`,
`∫ φ dExp(a) = (a / r) ∫ φ dExp(r) + (1 - a / r) ∫∫ φ(w + w') dExp(a)(w') dExp(r)(w)`. -/
theorem lintegral_expMeasure_eq_mix {a r : ℝ} (ha : 0 < a) (har : a < r) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂expMeasure a = ENNReal.ofReal (a / r) * ∫⁻ w, φ w ∂expMeasure r +
      ENNReal.ofReal (1 - a / r) * ∫⁻ w, ∫⁻ w', φ (w + w') ∂expMeasure a ∂expMeasure r := by
  have := isProbabilityMeasure_expMeasure ha
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
  conv_lhs => rw [expMeasure_eq_mix ha har]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hφ hmeas, smul_eq_mul, smul_eq_mul,
    lintegral_prod (fun p : ℝ × ℝ => φ (p.1 + p.2)) (hφ.comp hmeas).aemeasurable]

/-- **Thinning of exponential laws**, with integer rates `0 < a ≤ r`:
`∫ φ dExp(a) = ∫ (a φ(w) + (r - a) ∫ φ(w + w') dExp(a)(w')) / r dExp(r)(w)`. -/
theorem lintegral_expMeasure_natCast_eq_mix {a r : ℕ} (ha : 0 < a) (har : a ≤ r)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂expMeasure (a : ℝ) =
      ∫⁻ w, ((a : ℝ≥0∞) * φ w + ((r - a : ℕ) : ℝ≥0∞) * ∫⁻ w', φ (w + w') ∂expMeasure (a : ℝ)) /
        (r : ℝ≥0∞) ∂expMeasure (r : ℝ) := by
  have := isProbabilityMeasure_expMeasure (r := (a : ℝ)) (by exact_mod_cast ha)
  rcases har.lt_or_eq with har | rfl
  · have hr : (0 : ℝ) < r := by exact_mod_cast ha.trans har
    have har' : (a : ℝ) < r := by exact_mod_cast har
    have hΨ : Measurable fun w => ∫⁻ w', φ (w + w') ∂expMeasure (a : ℝ) :=
      (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    have h1 : ENNReal.ofReal ((a : ℝ) / r) = (a : ℝ≥0∞) / (r : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h2 : ENNReal.ofReal (1 - (a : ℝ) / r) = ((r - a : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
      have : 1 - (a : ℝ) / r = ((r - a : ℕ) : ℝ) / r := by
        rw [Nat.cast_sub har.le]
        field_simp
      rw [this, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [lintegral_expMeasure_eq_mix (by exact_mod_cast ha) har' hφ, h1, h2]
    simp_rw [ENNReal.add_div, ENNReal.mul_div_right_comm]
    rw [lintegral_add_left (hφ.const_mul _), lintegral_const_mul _ hφ,
      lintegral_const_mul _ hΨ]
  · have hc : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine lintegral_congr fun w => ?_
    rw [mul_comm, ENNReal.mul_div_cancel_right hc (ENNReal.natCast_ne_top a)]

/-! ### Integrals of exponentials against the exponential law -/

/-- `∫_{[a, ∞)} φ = ∫_{[0, ∞)} φ(a + ·)`. -/
private theorem setIntegral_Ici_eq_add (a : ℝ) (φ : ℝ → ℝ) :
    ∫ x in Ici a, φ x = ∫ z in Ici 0, φ (a + z) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding φ (Ici a)
  rw [Set.preimage_const_add_Ici, sub_self] at h
  exact h.symm

/-- **Memorylessness of the exponential law**, for integrals: for `t ≥ 0`,
`E[1{t ≤ E} φ(E)] = e^{-rt} E[φ(t + E)]`. From lean4-wastral
(`Wastral/Basic/Probability/ExponentialIntegrals.lean`). -/
theorem integral_expMeasure_ite_le (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ → ℝ) :
    ∫ x, (if t ≤ x then φ x else 0) ∂expMeasure r =
      exp (-(r * t)) * ∫ z, φ (t + z) ∂expMeasure r := by
  rw [integral_expMeasure hr, integral_expMeasure hr, ← integral_const_mul]
  have h1 : ∫ x in Ioi 0, r * exp (-(r * x)) * (if t ≤ x then φ x else 0) =
      ∫ x in Ici t, r * exp (-(r * x)) * φ x := by
    have : (fun x => r * exp (-(r * x)) * (if t ≤ x then φ x else 0)) =
        (Ici t).indicator (fun x => r * exp (-(r * x)) * φ x) := by
      funext x
      by_cases hx : t ≤ x <;> simp [hx, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_set ?_
    rcases ht.lt_or_eq with ht | ht
    · rw [Set.inter_eq_right.2 (Set.Ici_subset_Ioi.2 ht)]
    · subst ht
      rw [Set.inter_eq_left.2 Set.Ioi_subset_Ici_self]
      exact Ioi_ae_eq_Ici
  rw [h1, setIntegral_Ici_eq_add, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [show -(r * (t + z)) = -(r * t) + -(r * z) by ring, exp_add]
  ring

/-- `x ↦ e^{-cx}` is integrable against the exponential law of rate `r > 0`, for `c ≥ 0`. From
lean4-wastral (`Wastral/Basic/Probability/ExponentialIntegrals.lean`). -/
theorem integrable_exp_neg_mul_expMeasure (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => exp (-(c * x))) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_expMeasure r] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hc hx

/-- `E[1{E ≥ f} e^{-cE}] = e^{-(r + c) f} r / (r + c)` for `E` exponential of rate `r > 0`,
`c ≥ 0` and `f ≥ 0`. From lean4-wastral (`Wastral/Basic/Probability/ExponentialIntegrals.lean`). -/
theorem integral_expMeasure_ite_le_exp (hr : 0 < r) {c f : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) :
    ∫ a, (if f ≤ a then exp (-(c * a)) else 0) ∂expMeasure r =
      exp (-((r + c) * f)) * (r / (r + c)) := by
  rw [integral_expMeasure_ite_le hr hf]
  have : ∀ z, exp (-(c * (f + z))) = exp (-(c * f)) * exp (-(c * z)) := fun z => by
    rw [← exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_neg_mul_expMeasure hr (by linarith),
    show -((r + c) * f) = -(r * f) + -(c * f) by ring, exp_add]
  ring

/-- `E[1{E < f} e^{-cE}] = r / (r + c) (1 - e^{-(r + c) f})` for `E` exponential of rate `r > 0`,
`c ≥ 0` and `f ≥ 0`. From lean4-wastral (`Wastral/Basic/Probability/ExponentialIntegrals.lean`). -/
theorem integral_expMeasure_ite_lt_exp (hr : 0 < r) {c f : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) :
    ∫ a, (if a < f then exp (-(c * a)) else 0) ∂expMeasure r =
      r / (r + c) * (1 - exp (-((r + c) * f))) := by
  have := isProbabilityMeasure_expMeasure hr
  have h : ∀ a, (if a < f then exp (-(c * a)) else 0) =
      exp (-(c * a)) - (if f ≤ a then exp (-(c * a)) else 0) := by
    intro a
    by_cases ha : a < f
    · simp [ha, not_le.2 ha]
    · simp [ha, not_lt.1 ha]
  simp_rw [h]
  have hi := integrable_exp_neg_mul_expMeasure hr hc
  rw [integral_sub hi (Integrable.of_bound (Measurable.ite measurableSet_Ici (by fun_prop)
      measurable_const).aestronglyMeasurable 1 ?_),
    integral_exp_neg_mul_expMeasure hr (by linarith), integral_expMeasure_ite_le_exp hr hc hf]
  · ring
  · filter_upwards [ae_nonneg_expMeasure r] with x hx
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hc hx
    · simp

end ProbabilityTheory
