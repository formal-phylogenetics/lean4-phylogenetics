module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A sum over a list as a sum over its positions

## Main results

* `List.sum_map_eq_sum_range`: the sum of `f` over the entries of a list is the sum over the
  positions `i < l.length` of `f` at the entry `l[i]`.

## Sources

From lean4-wastral (`Wastral/Length/MSCTimes/GoodForest.lean`, `List.sum_map_eq_sum_range`, over
`ℝ`), <https://github.com/formal-phylogenetics>.
-/

@[expose] public section

namespace List

/-- A sum over a list as a sum over its positions. -/
theorem sum_map_eq_sum_range {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, (l[i]?).elim 0 f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

end List
