module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# Injectivity of a vector of four elements

## Main results

* `Matrix.injective_vecFour`: `![a, b, c, d]` is injective when its entries are pairwise distinct,
  the case of four entries of Mathlib's `Matrix.injective_pair_iff_ne`.

## Sources

From the repositories of the collection, <https://github.com/formal-phylogenetics>: lean4-wastral
(`Wastral/Length/MSCTimes/Quartet.lean`, `injective_vecFour`), lean4-snaq
(`Snaq/Components/Root.lean`, `injective_four`), lean4-camus and lean4-phylogenetics
(`Phylogenetics/NMSC/Level1/Displays.lean`).
-/

@[expose] public section

namespace Matrix

variable {α : Type*}

/-- Four pairwise distinct elements give an injective vector `![a, b, c, d]`. -/
theorem injective_vecFour {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end Matrix
