module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.WithBot

/-!
# Comparing a measurable real function with an extended bound

## Main results

* `Measurable.measurableSet_coe_lt`: for a measurable real function `t` and `b : WithTop ℝ`, the
  set where `(t ω : WithTop ℝ) < b` is measurable.
-/

@[expose] public section

open MeasureTheory

/-- The set where a measurable real function is below a bound in `WithTop ℝ` is measurable. -/
theorem Measurable.measurableSet_coe_lt {Ω : Type*} [MeasurableSpace Ω] {t : Ω → ℝ}
    (ht : Measurable t) (b : WithTop ℝ) : MeasurableSet {ω | ((t ω : ℝ) : WithTop ℝ) < b} := by
  cases b with
  | top => simp
  | coe y =>
    simp only [WithTop.coe_lt_coe]
    exact measurableSet_lt ht measurable_const
