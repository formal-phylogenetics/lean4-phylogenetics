module

public import Phylogenetics.Tree.Splits

/-!
# The quartet graph of good and bad edges

Quartet MaxCut (Snir, Rao 2010, Section 2.2) builds from the quartet trees a graph on the taxa: each
quartet tree `A, B | C, D` adds the bad edges `(A, B)`, `(C, D)` (its cherries) and the good edges
`(A, C)`, `(A, D)`, `(B, C)`, `(B, D)`. Weighted Quartet MaxCut (Avni, Cohen, Snir 2015) adds the
weight of each quartet tree to its six edges, which with weights `0` and `1` is the graph of a set of
quartet trees counted with multiplicity.

* `badEdge w X Y`, `goodEdge w X Y`: the weights of the edges `(X, Y)` for the weights `w`.
* `cutObjective G B α E`: the objective of the cut `E | Eᶜ`, good edges of weight `1` and bad edges
  of weight `-α` (Snir, Rao 2010, Eq. 1).
* `badEdge_goodEdge_single`: the six edges of one quartet tree.

## References

* S. Snir, S. Rao, *Quartets MaxCut: A Divide and Conquer Quartets Algorithm*, IEEE/ACM Trans.
  Comput. Biol. Bioinform. 7 (2010) 704–718, Sections 2.2 and 2.3.
* E. Avni, R. Cohen, S. Snir, *Weighted Quartets Phylogenetics*, Syst. Biol. 64 (2015) 233–242.
-/

@[expose] public noncomputable section

namespace Phylogenetics.Amalgamation

open Finset

variable {L : Type*} [DecidableEq L]

section Graph

variable [Fintype L]

/-- The weight of the bad edge `(X, Y)` of the quartet graph of the weighted quartet trees `w`: the
total weight of the quartet trees in which `X, Y` form a cherry. -/
def badEdge (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if ({X, Y} : Finset L) ∈ q.val then w q else 0

open scoped Classical in
/-- The weight of the good edge `(X, Y)` of the quartet graph: the total weight of the quartet trees in
which `X` and `Y` are in different cherries. -/
def goodEdge (w : QuartetTree L → ℝ) (X Y : L) : ℝ :=
  ∑ q, if Separated q X Y then w q else 0

/-- The objective of the cut between the labels `E` and the others, for good and bad edge weights `G`,
`B` and the ratio `α`: `∑_{X ∈ E, Y ∉ E} (G[X, Y] - α B[X, Y])` (Snir, Rao 2010, Eq. 1). -/
def cutObjective (G B : L → L → ℝ) (α : ℝ) (E : Finset L) : ℝ :=
  ∑ X ∈ E, ∑ Y ∈ Eᶜ, (G X Y - α * B X Y)

open scoped Classical in
/-- A quartet tree `A, B | C, D` of weight `1` (and every other of weight `0`) adds `1` to the bad
edges `(A, B)`, `(C, D)` and to the four good edges `(A, C)`, `(A, D)`, `(B, C)`, `(B, D)`, and
nothing to the other edges (Snir, Rao 2010, Section 2.2, Fig. 3). -/
theorem badEdge_goodEdge_single {A B C D : L} (h4 : ({A, B, C, D} : Finset L).card = 4) (X Y : L) :
    badEdge (fun q => if q = quartetTree A B C D h4 then 1 else 0) X Y =
        (if ({X, Y} : Finset L) = {A, B} ∨ ({X, Y} : Finset L) = {C, D} then 1 else 0) ∧
      goodEdge (fun q => if q = quartetTree A B C D h4 then 1 else 0) X Y =
        (if (X ∈ ({A, B} : Finset L) ∧ Y ∈ ({C, D} : Finset L)) ∨
            (X ∈ ({C, D} : Finset L) ∧ Y ∈ ({A, B} : Finset L)) then 1 else 0) := by
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := Finset.ne_of_card_four h4
  constructor
  · unfold badEdge
    rw [Finset.sum_eq_single (quartetTree A B C D h4) (fun q _ hq => by simp [hq])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · unfold goodEdge
    rw [Finset.sum_eq_single (quartetTree A B C D h4) (fun q _ hq => by simp [hq])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, Separated, quartetTree_taxa, quartetTree_val]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    grind

end Graph

end Phylogenetics.Amalgamation
