module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Insert

/-!
# Pairs of elements of a finite set, and traces on a subset

## Main results

* `Finset.pair_eq_pair_iff`: two pairs are equal exactly when their elements agree in some order,
  as `Set.pair_eq_pair_iff` says for sets.
* `Finset.mem_iff_of_subtype_eq`: two sets with the same trace on `S` contain the same elements of
  `S`.

## Sources

From the repositories of the collection, <https://github.com/formal-phylogenetics>:
`Finset.pair_eq_pair_iff` from lean4-astral (`Astral/Basic/Finset.lean`); `Finset.mem_iff_of_subtype_eq`
from lean4-allman2011 (`Allman2011/Basic/Data/Finset/Basic.lean`) and lean4-phylogenetics
(`Phylogenetics.rl_mem_iff_of_subtype_eq`).
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Two pairs are equal exactly when their elements agree in some order. -/
theorem pair_eq_pair_iff {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← coe_inj, coe_pair, coe_pair]
  exact Set.pair_eq_pair_iff

/-- Two sets with the same trace on `S` contain the same elements of `S`. -/
theorem mem_iff_of_subtype_eq {S A C : Finset α}
    (h : C.subtype (· ∈ S) = A.subtype (· ∈ S)) {x : α} (hx : x ∈ S) : x ∈ C ↔ x ∈ A := by
  have h1 : (⟨x, hx⟩ : S) ∈ C.subtype (· ∈ S) ↔ (⟨x, hx⟩ : S) ∈ A.subtype (· ∈ S) := by
    rw [h]
  simpa only [mem_subtype] using h1

end Finset
