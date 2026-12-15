module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Hierarchy.Counts
public import Mathlib.Data.Rat.Cast.Order

/-!
# Internal edges, the false negative rate and the normalized Robinson–Foulds distance

An estimated tree `T'` is compared with a reference tree `T` through the sides of their internal
edges (`internalSides`, both sides with at least two taxa).

* `card_internalSides`: a binary tree on `n ≥ 3` taxa has `2 (n - 3)` sides of internal edges, so
  that two binary trees on the same taxa have as many (`IsBinaryTree.card_internalSides_eq`).
* `internalSides_sdiff_internalSides`: the internal sides of `T` missing from `T'` are those missing
  from the internal sides of `T'`.
* `fnRate T T'`: the false negative rate of `T'` against `T`, the fraction of the internal sides of
  `T` missing from `T'`; `nrfDistance T T'`: the normalized Robinson–Foulds distance, the internal
  sides of either tree missing from the other over those of both. Both are rational numbers; their
  real values are `cast_fnRate` and `cast_nrfDistance`.
* `fnRate_eq_nrfDistance`: for two binary trees, the two agree.

Each internal edge counts as its two sides, in the numerators and the denominators, which changes no
rate.

## Sources

lean4-astral-iii (`AstralIII/Evaluation.lean`: `fnRate`, `nrf`, `fn_eq_nrf`), lean4-astral-multi
(`AstralMulti/Evaluation.lean`: the real forms and `fnRate_eq_nrfDistance`), lean4-tree-qmc
(`TreeQmc/Evaluation.lean`), and lean4-phylo-tree-of-blobs (`TreeOfBlobs/TreeCounts.lean`,
`card_internalSides`), <https://github.com/formal-phylogenetics>.
-/

@[expose] public noncomputable section

namespace Phylogenetics

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Internal sides -/

/-- The sides of a tree on at least two taxa that are not internal are the singletons and their
complements. -/
private theorem filter_not_internal {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hX : 2 ≤ Fintype.card X) :
    T.filter (fun A => ¬ (2 ≤ A.card ∧ 2 ≤ Aᶜ.card)) =
      univ.filter (fun A : Finset X => A.card = 1 ∨ Aᶜ.card = 1) := by
  have hSF := hT.isSplitFamily hX
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hA, hn⟩
    have h1 := card_pos.2 (hSF.nonempty A hA)
    have h2 := card_pos.2 (hSF.compl_nonempty A hA)
    omega
  · rintro (h | h)
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      exact ⟨hSF.singleton_mem x, by omega⟩
    · obtain ⟨x, hx⟩ := card_eq_one.1 h
      refine ⟨?_, by omega⟩
      have := hSF.compl_mem _ (hSF.singleton_mem x)
      rwa [← hx, compl_compl] at this

/-- On at least three taxa, the singletons and their complements are twice as many as the taxa. -/
private theorem card_filter_card_eq_one (h3 : 3 ≤ Fintype.card X) :
    (univ.filter fun A : Finset X => A.card = 1 ∨ Aᶜ.card = 1).card = 2 * Fintype.card X := by
  have e : (univ.filter fun A : Finset X => A.card = 1 ∨ Aᶜ.card = 1) =
      univ.image (fun x => ({x} : Finset X)) ∪ univ.image (fun x => ({x} : Finset X)ᶜ) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, card_eq_one]
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, hx⟩)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, by rw [← hx, compl_compl]⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, compl_compl _⟩
  have hd : Disjoint (univ.image fun x => ({x} : Finset X))
      (univ.image fun x => ({x} : Finset X)ᶜ) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hA
    obtain ⟨y, -, hy⟩ := mem_image.1 hA'
    have := congrArg card hy
    rw [card_compl, card_singleton, card_singleton] at this
    omega
  rw [e, card_union_of_disjoint hd,
    card_image_of_injective _ (fun x y h => singleton_injective h),
    card_image_of_injective _ (fun x y h => singleton_injective (compl_injective h)), card_univ,
    two_mul]

/-- **A binary tree on `n ≥ 3` taxa has `n - 3` internal edges**: `2 (n - 3)` sides, the sides of
its `2n - 3` edges but those of the pendant edges. From lean4-phylo-tree-of-blobs
(`TreeOfBlobs/TreeCounts.lean`). -/
theorem card_internalSides {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (h3 : 3 ≤ Fintype.card X) : (internalSides T).card + 6 = 2 * Fintype.card X := by
  have hX : 2 ≤ Fintype.card X := by omega
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  have hu : IsUnrootedTree (unroot H) := ⟨H, hH.1, rfl⟩
  have e := card_filter_add_card_filter_not (s := unroot H)
    (fun A : Finset X => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
  rw [filter_not_internal hu hX, counts_card_unroot hH hX, card_filter_card_eq_one h3] at e
  unfold internalSides
  omega

/-- Two binary trees on the same taxa have as many sides of internal edges. -/
theorem IsBinaryTree.card_internalSides_eq {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : (internalSides T).card = (internalSides T').card := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
    obtain ⟨H', hH', rfl⟩ := isBinaryTree_iff.1 hT'
    have hu : IsUnrootedTree (unroot H) := ⟨H, hH.1, rfl⟩
    have hu' : IsUnrootedTree (unroot H') := ⟨H', hH'.1, rfl⟩
    have e := card_filter_add_card_filter_not (s := unroot H)
      (fun A : Finset X => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
    have e' := card_filter_add_card_filter_not (s := unroot H')
      (fun A : Finset X => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card)
    rw [filter_not_internal hu hX, counts_card_unroot hH hX] at e
    rw [filter_not_internal hu' hX, counts_card_unroot hH' hX] at e'
    unfold internalSides
    omega
  · have hempty : ∀ {T : Finset (Finset X)}, IsBinaryTree T → T = ∅ := by
      intro T hT
      obtain ⟨H, hH, rfl, -⟩ := hT
      exact eq_empty_of_forall_notMem fun A hA =>
        hX (IsUnrootedTree.two_le_card_of_mem ⟨H, hH, rfl⟩ hA)
    rw [hempty hT, hempty hT']

/-- An internal side of `T` that is a side of `T'` is an internal side of `T'`: the internal sides
of `T` missing from `T'` are those missing from the internal sides of `T'`. -/
theorem internalSides_sdiff_internalSides (T T' : Finset (Finset X)) :
    internalSides T \ internalSides T' = internalSides T \ T' := by
  ext A
  simp only [internalSides, mem_sdiff, mem_filter]
  tauto

/-! ### The false negative rate and the normalized Robinson–Foulds distance -/

/-- The false negative rate of the estimated tree `T'` against the reference tree `T`: the fraction
of the internal sides of `T` missing from `T'`. -/
def fnRate (T T' : Finset (Finset X)) : ℚ :=
  ((internalSides T \ T').card : ℚ) / (internalSides T).card

/-- The normalized Robinson–Foulds distance between `T` and `T'`: the internal sides of either tree
missing from the other, over the internal sides of both. -/
def nrfDistance (T T' : Finset (Finset X)) : ℚ :=
  (((internalSides T \ T').card + (internalSides T' \ T).card : ℕ) : ℚ) /
    ((internalSides T).card + (internalSides T').card : ℕ)

/-- The false negative rate as a real number. -/
theorem cast_fnRate (T T' : Finset (Finset X)) :
    ((fnRate T T' : ℚ) : ℝ) =
      ((internalSides T \ internalSides T').card : ℝ) / (internalSides T).card := by
  rw [fnRate, internalSides_sdiff_internalSides]
  push_cast
  rfl

/-- The normalized Robinson–Foulds distance as a real number. -/
theorem cast_nrfDistance (T T' : Finset (Finset X)) :
    ((nrfDistance T T' : ℚ) : ℝ) =
      (((internalSides T \ internalSides T').card +
          (internalSides T' \ internalSides T).card : ℕ) : ℝ) /
        ((internalSides T).card + (internalSides T').card : ℕ) := by
  rw [nrfDistance, internalSides_sdiff_internalSides, internalSides_sdiff_internalSides]
  push_cast
  rfl

/-- **For two binary trees, the false negative rate is the normalized Robinson–Foulds distance.**
The two trees have as many internal sides, so each misses as many of the other's as the other
misses of its own. -/
theorem fnRate_eq_nrfDistance {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') : fnRate T T' = nrfDistance T T' := by
  have hc := hT.card_internalSides_eq hT'
  have hd : (internalSides T' \ T).card = (internalSides T \ T').card := by
    rw [← internalSides_sdiff_internalSides T' T, ← internalSides_sdiff_internalSides T T']
    have e := card_sdiff_add_card_inter (internalSides T) (internalSides T')
    have e' := card_sdiff_add_card_inter (internalSides T') (internalSides T)
    rw [inter_comm] at e'
    omega
  unfold fnRate nrfDistance
  rw [hd, ← hc]
  push_cast
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

end Phylogenetics
