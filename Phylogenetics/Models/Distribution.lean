module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probability distributions on a finite set

A probability distribution on a finite type `α`, given by its probabilities `π : α → ℝ`, has
nonnegative probabilities summing to one (`Phylogenetics.IsDist`): it is the vector of weights of a
point of Mathlib's standard simplex `Convexity.StdSimplex ℝ α` (`isDist_iff_mem_range_weights`). A
distribution with every probability positive (`Phylogenetics.IsPosDist`) is a point of the open
simplex: the stationary distributions of the substitution models are of this kind.

## Main results

* `Phylogenetics.IsDist`, `IsDist.nonneg`, `IsDist.sum_eq_one`, and the bridge
  `isDist_iff_mem_range_weights` to the standard simplex.
* `Phylogenetics.IsPosDist`, `IsPosDist.pos`, `IsPosDist.isDist`.
* `IsDist.toPMF`, `IsDist.toPMF_apply`: the distribution as a `PMF`.

## Sources

`IsDist`, `IsDist.toPMF` and `IsDist.toPMF_apply` come from lean4-phylo-network
(`PhyloNetwork/Testing/IID.lean`), and `IsPosDist` from lean4-caster
(`Caster/Foundations/Substitution.lean`, `IsPosDistribution`),
<https://github.com/formal-phylogenetics>.
lean4-caster's `IsDistribution` is `IsDist`; lean4-tinnik's `ClosedSimplex` and `OpenSimplex` are
`IsDist` and `IsPosDist` on `Fin 3` (`isDist_iff`, `isPosDist_iff`).
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

variable {α : Type*} [Fintype α]

/-- `π` is a probability distribution on the finite type `α`: its probabilities are nonnegative
and sum to one. -/
def IsDist (π : α → ℝ) : Prop := (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

/-- `π` is a probability distribution with every probability positive. -/
def IsPosDist (π : α → ℝ) : Prop := (∀ x, 0 < π x) ∧ ∑ x, π x = 1

variable {π : α → ℝ}

theorem isDist_iff : IsDist π ↔ (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 := Iff.rfl

theorem isPosDist_iff : IsPosDist π ↔ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 := Iff.rfl

/-- A distribution is the vector of weights of a point of the standard simplex. -/
theorem isDist_iff_mem_range_weights :
    IsDist π ↔ π ∈ Set.range fun w : Convexity.StdSimplex ℝ α => (w.weights : α → ℝ) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [IsDist, Set.mem_iInter]

theorem IsDist.nonneg (h : IsDist π) (x : α) : 0 ≤ π x := h.1 x

theorem IsDist.sum_eq_one (h : IsDist π) : ∑ x, π x = 1 := h.2

theorem IsPosDist.pos (h : IsPosDist π) (x : α) : 0 < π x := h.1 x

theorem IsPosDist.sum_eq_one (h : IsPosDist π) : ∑ x, π x = 1 := h.2

/-- A distribution with positive probabilities is a distribution. -/
theorem IsPosDist.isDist (h : IsPosDist π) : IsDist π := ⟨fun x => (h.1 x).le, h.2⟩

/-- The distribution `π`, as a `PMF`. -/
def IsDist.toPMF (hd : IsDist π) : PMF α :=
  PMF.ofFintype (fun g => ENNReal.ofReal (π g)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => hd.1 g, hd.2, ENNReal.ofReal_one])

theorem IsDist.toPMF_apply (hd : IsDist π) (g : α) : hd.toPMF g = ENNReal.ofReal (π g) := rfl

end Phylogenetics
