module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# A term of a vector-matrix product with nonnegative entries

## Main results

* `Matrix.le_vecMul`: with nonnegative entries, `μ i * M i j ≤ (μ ᵥ* M) j`.

## Sources

From lean4-snaq (`Snaq/Identifiability/Separation.lean`, `Snaq.le_vecMul`) and lean4-camus
(`Camus/External/NMSC/Pattern.lean`), <https://github.com/formal-phylogenetics>.
-/

@[expose] public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- With nonnegative entries, one term of `μ ᵥ* M` bounds it from below. -/
theorem le_vecMul {μ : m → R} {M : Matrix m n R} (hμ : ∀ i, 0 ≤ μ i) (hM : ∀ i j, 0 ≤ M i j)
    (i : m) (j : n) : μ i * M i j ≤ (μ ᵥ* M) j :=
  Finset.single_le_sum (f := fun i => μ i * M i j) (fun i _ => mul_nonneg (hμ i) (hM i j))
    (Finset.mem_univ i)

end Matrix
