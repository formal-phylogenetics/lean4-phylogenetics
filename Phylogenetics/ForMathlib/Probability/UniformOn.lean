module

public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Integrals against the uniform law on `Fin n`

## Main results

* `ProbabilityTheory.lintegral_uniformOn_fin`: the lower integral against the uniform law on
  `Fin n` is the average of the values.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The lower integral against the uniform law on `Fin n` is the average. -/
theorem lintegral_uniformOn_fin {n : ℕ} [NeZero n] (f : Fin n → ℝ≥0∞) :
    ∫⁻ q, f q ∂uniformOn (Set.univ : Set (Fin n)) = (∑ q, f q) / (n : ℝ≥0∞) := by
  rw [lintegral_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.div_eq_inv_mul, mul_one,
    mul_comm]

end ProbabilityTheory
