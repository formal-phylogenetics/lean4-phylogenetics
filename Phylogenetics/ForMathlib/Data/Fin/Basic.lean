module

public import Mathlib.Algebra.Group.Fin.Basic

/-!
# A position on a circle is not its successor

## Main results

* `Fin.add_one_ne_self`: in `Fin n`, `n ≥ 2`, no `i` equals `i + 1`.

## Sources

From lean4-nanuq (`Nanuq/SplitsGraphs/CycleSplits.lean`, `CS.add_one_ne`),
<https://github.com/formal-phylogenetics>.
-/

@[expose] public section

namespace Fin

/-- In `Fin n` with `2 ≤ n`, adding one moves every element. -/
theorem add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega)] at h1
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1
    omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at h1
    omega

end Fin
