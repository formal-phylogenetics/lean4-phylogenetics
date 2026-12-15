module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite sets of two, four and five elements

## Main results

* `Finset.card_four_of_ne`, `Finset.ne_of_card_four`: four elements are pairwise distinct exactly
  when they form a set of four.
* `Finset.ne_of_card_eq_five`: the elements of a set of five, written out, are pairwise distinct.
* `Fintype.exists_card_eq_four`, `Fintype.eq_or_eq_or_eq_or_eq_of_card_eq_four`: a type of four
  elements has four distinct ones, and they are all of its elements.
* `Finset.exists_eq_pair_of_mem`: a set of two elements is `{x, y}` for each of its elements `x`.
* `Finset.card_inter_pair`: the number of elements of a pair in a set.
* `Finset.card_image_eq_of_iff`: two maps that identify the same elements of a set have images of
  the same size.

## Sources

From the repositories of the collection, <https://github.com/formal-phylogenetics>:
`Finset.card_four_of_ne` from lean4-banos2019 (`Banos2019/Basic/Data/Finset/Card.lean`), and also
lean4-phylogenetics (`Phylogenetics.TreeMetric.card_four_of_ne`) and lean4-allman2011
(`Finset.card_eq_four_of_ne`); `Finset.ne_of_card_four` from lean4-phylogenetics
(`Phylogenetics.ne_of_card_four`); `Finset.ne_of_card_eq_five`, `Fintype.exists_card_eq_four` and
`Fintype.eq_or_eq_or_eq_or_eq_of_card_eq_four` from lean4-allman2023
(`Allman2023/Basic/Data/Finset/Card.lean`); `Finset.exists_eq_pair_of_mem` from lean4-phylogenetics
(`Phylogenetics/Tree/AstralDP.lean`) and lean4-phylo-network
(`PhyloNetwork/External/Rhodes2020/Theorem2.lean`); `Finset.card_inter_pair` from lean4-qmc
(`Qmc/Graph.lean`) and lean4-caster (`Caster/Consistency.lean`, `cons_card_inter_pair`);
`Finset.card_image_eq_of_iff` from lean4-nanuq (`Nanuq/SplitSystems/GroveStructure/Splits.lean`)
and lean4-astral-pro (`AstralPro/Rooting/Claim1.lean`, `GeneTree.root_card_image_congr`).
-/

@[expose] public section

open Finset

variable {α β γ : Type*}

namespace Finset

section DecidableEq

variable [DecidableEq α]

/-- Four pairwise distinct elements make a set of four. -/
theorem card_four_of_ne {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : #({a, b, c, d} : Finset α) = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
    card_pair hcd]

/-- Four elements forming a set of four are pairwise distinct. -/
theorem ne_of_card_four {a b c d : α} (h : #({a, b, c, d} : Finset α) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ u v w z : α, #({u, v, w, z} : Finset α) = 4 → u ≠ v := by
    rintro u v w z h rfl
    have : #({u, u, w, z} : Finset α) ≤ 3 := by
      rw [insert_idem]; exact card_le_three
    omega
  refine ⟨key _ _ _ _ h, ?_, ?_, ?_, ?_, ?_⟩
  · apply key a c b d; rw [← h]; congr 1; grind
  · apply key a d b c; rw [← h]; congr 1; grind
  · apply key b c a d; rw [← h]; congr 1; grind
  · apply key b d a c; rw [← h]; congr 1; grind
  · apply key c d a b; rw [← h]; congr 1; grind

/-- The five elements of a set of five are pairwise distinct. -/
theorem ne_of_card_eq_five {a b c d e : α} (h : #({a, b, c, d, e} : Finset α) = 5) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have key : ∀ u v w z t : α, #({u, v, w, z, t} : Finset α) = 5 → u ≠ v := by
    rintro u v w z t h rfl
    have : #({u, u, w, z, t} : Finset α) ≤ 4 := by
      rw [insert_idem]; exact card_le_four
    omega
  refine ⟨key _ _ _ _ _ h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply key a c b d e; rw [← h]; congr 1; grind
  · apply key a d b c e; rw [← h]; congr 1; grind
  · apply key a e b c d; rw [← h]; congr 1; grind
  · apply key b c a d e; rw [← h]; congr 1; grind
  · apply key b d a c e; rw [← h]; congr 1; grind
  · apply key b e a c d; rw [← h]; congr 1; grind
  · apply key c d a b e; rw [← h]; congr 1; grind
  · apply key c e a b d; rw [← h]; congr 1; grind
  · apply key d e a b c; rw [← h]; congr 1; grind

/-- A set of two elements that contains `x` is `{x, y}` for some `y`. -/
theorem exists_eq_pair_of_mem {s : Finset α} {x : α} (hs : #s = 2) (hx : x ∈ s) :
    ∃ y, s = {x, y} := by
  obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 hs
  rcases mem_insert.1 hx with rfl | h
  · exact ⟨b, rfl⟩
  · rw [mem_singleton] at h
    subst h
    exact ⟨a, pair_comm _ _⟩

/-- The number of elements of a pair of distinct elements that lie in a set. -/
theorem card_inter_pair (s : Finset α) {a b : α} (hab : a ≠ b) :
    #(s ∩ {a, b}) = (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) := by
  have : s ∩ {a, b} = ({a, b} : Finset α).filter (· ∈ s) := by
    ext z; simp only [mem_inter, mem_filter]; tauto
  rw [this, card_filter, sum_pair hab]

end DecidableEq

/-- Two maps that identify the same elements of `s` have images with the same number of
elements. -/
theorem card_image_eq_of_iff [DecidableEq β] [DecidableEq γ] {s : Finset α} {f : α → β}
    {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : #(s.image f) = #(s.image g) := by
  set P := s.image fun x => (f x, g x)
  have h1 : P.image Prod.fst = s.image f := by rw [image_image]; rfl
  have h2 : P.image Prod.snd = s.image g := by rw [image_image]; rfl
  have e1 : #(P.image Prod.fst) = #P := card_image_of_injOn fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact Prod.ext hpq ((h x hx y hy).1 hpq)
  have e2 : #(P.image Prod.snd) = #P := card_image_of_injOn fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact Prod.ext ((h x hx y hy).2 hpq) hpq
  rw [← h1, ← h2, e1, e2]

end Finset

namespace Fintype

variable [Fintype α] [DecidableEq α]

/-- A type of four elements has four distinct ones. -/
theorem exists_card_eq_four (hcard : Fintype.card α = 4) :
    ∃ a b c d : α, #({a, b, c, d} : Finset α) = 4 := by
  have hu : #(Finset.univ : Finset α) = 4 := by rw [Finset.card_univ, hcard]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ : Finset α) by omega)
  obtain ⟨b, c, d, -, -, -, he⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem ha, hu] : #((Finset.univ : Finset α).erase a) = 3)
  refine ⟨a, b, c, d, ?_⟩
  rw [← he, Finset.insert_erase ha, hu]

/-- Four distinct elements of a type of four are all of its elements. -/
theorem eq_or_eq_or_eq_or_eq_of_card_eq_four (hcard : Fintype.card α = 4) {a b c d : α}
    (h : #({a, b, c, d} : Finset α) = 4) (x : α) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  have hu : ({a, b, c, d} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ (h.trans hcard.symm)
  have := Finset.mem_univ x
  rw [← hu] at this
  simpa using this

end Fintype
