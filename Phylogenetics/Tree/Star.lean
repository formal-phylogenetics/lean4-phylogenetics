module

public import Phylogenetics.Tree.Splits

/-!
# The star tree

The star tree on the taxa `S` is the tree of depth one, in which all the taxa are sister taxa: its
splits are its pendant edges.

* `starTree S`, `mem_starTree`: its sides, the singletons and their complements that are nonempty
  and proper.
* `isUnrootedTree_starTree`: it is an unrooted tree on every nonempty set of taxa.
* `starTree_eq_of_two_le`, `mem_starTree_of_two_le`: on at least two taxa, its sides are all the
  singletons and their complements.

## Sources

The star tree with which Quartet MaxCut starts (step 2 of QMC). The form on at least two taxa is the
star tree of lean4-astral-ii (`AstralII/Trees.lean`) and lean4-astral-iii
(`AstralIII/Polytree.lean`), <https://github.com/formal-phylogenetics>.

## References

* S. Snir, S. Rao, *Quartets MaxCut: A Divide and Conquer Quartets Algorithm*, IEEE/ACM Trans.
  Comput. Biol. Bioinform. 7 (2010) 704–718, Section 2.5.
-/

@[expose] public section

namespace Phylogenetics

open Finset

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The tree of depth one on the taxa `S`, all of them sister taxa: its splits are its pendant
edges. -/
def starTree : Finset (Finset S) :=
  (univ.image (fun x => ({x} : Finset S)) ∪ univ.image (fun x => ({x}ᶜ : Finset S))).filter
    fun A => A.Nonempty ∧ Aᶜ.Nonempty

variable {S}

theorem mem_starTree {A : Finset S} :
    A ∈ starTree S ↔ (∃ x, A = {x} ∨ A = {x}ᶜ) ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  unfold starTree
  simp only [mem_filter, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩ | ⟨x, rfl⟩, h⟩
    · exact ⟨⟨x, Or.inl rfl⟩, h⟩
    · exact ⟨⟨x, Or.inr rfl⟩, h⟩
  · rintro ⟨⟨x, rfl | rfl⟩, h⟩
    · exact ⟨Or.inl ⟨x, rfl⟩, h⟩
    · exact ⟨Or.inr ⟨x, rfl⟩, h⟩

/-- The star is an unrooted tree on every nonempty set of taxa. -/
theorem isUnrootedTree_starTree [Nonempty S] : IsUnrootedTree (starTree S) := by
  by_cases h2 : 2 ≤ Fintype.card S
  · rw [isUnrootedTree_iff h2]
    have hcompl : ∀ x : S, ({x}ᶜ : Finset S).Nonempty := by
      intro x
      rw [← card_pos, card_compl, card_singleton]
      omega
    refine ⟨fun A hA => (mem_starTree.1 hA).2.1, fun A hA => (mem_starTree.1 hA).2.2,
      fun A hA => ?_, fun x => mem_starTree.2 ⟨⟨x, Or.inl rfl⟩, singleton_nonempty x, hcompl x⟩,
      fun A hA B hB => ?_⟩
    · obtain ⟨⟨x, hx⟩, hne, hcne⟩ := mem_starTree.1 hA
      refine mem_starTree.2 ⟨⟨x, ?_⟩, hcne, by rwa [compl_compl]⟩
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (compl_compl _)
    · obtain ⟨⟨x, hx⟩, -⟩ := mem_starTree.1 hA
      obtain ⟨⟨y, hy⟩, -⟩ := mem_starTree.1 hB
      by_cases hxy : x = y
      · subst hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl subset_rfl
        · exact Or.inr (Or.inr (Or.inl disjoint_compl_right))
        · exact Or.inr (Or.inr (Or.inl disjoint_compl_left))
        · exact Or.inl subset_rfl
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (disjoint_singleton.2 hxy)))
        · exact Or.inl (by simpa using Ne.symm hxy)
        · exact Or.inr (Or.inl (by simpa using hxy))
        · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun z => ?_)))
          by_cases hz : z = x
          · subst hz
            exact mem_union_right _ (by simpa using hxy)
          · exact mem_union_left _ (by simpa using hz)
  · -- One taxon: the star has no split, and is the unrooting of the hierarchy `{univ}`.
    have h1 : Fintype.card S = 1 := by
      have := Fintype.card_pos (α := S)
      omega
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h1
    have huniv : (univ : Finset S) = {x} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_univ x, fun y _ => hx y⟩
    have hempty : starTree S = ∅ := by
      refine eq_empty_of_forall_notMem fun A hA => ?_
      obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_starTree.1 hA
      exact (mem_compl.1 hb) (by rw [hx b, ← hx a]; exact ha)
    refine ⟨{univ}, ⟨mem_singleton_self _, fun y => ?_, fun A hA => ?_, fun A hA B hB => ?_⟩, ?_⟩
    · rw [mem_singleton, huniv, hx y]
    · rw [mem_singleton.1 hA]
      exact univ_nonempty
    · rw [mem_singleton.1 hA, mem_singleton.1 hB]
      exact Or.inl subset_rfl
    · rw [hempty, unroot]
      simp

/-- On at least two taxa, the sides of the star tree are all the singletons and their complements.
The star tree of lean4-astral-ii (`AstralII/Trees.lean`) and lean4-astral-iii
(`AstralIII/Polytree.lean`), <https://github.com/formal-phylogenetics>, is this union. -/
theorem starTree_eq_of_two_le (hS : 2 ≤ Fintype.card S) :
    starTree S =
      univ.image (fun x => ({x} : Finset S)) ∪ univ.image (fun x => ({x}ᶜ : Finset S)) := by
  have hc : ∀ x : S, ({x}ᶜ : Finset S).Nonempty := by
    intro x
    rw [← card_pos, card_compl, card_singleton]
    omega
  unfold starTree
  refine filter_true_of_mem fun A hA => ?_
  rcases mem_union.1 hA with h | h <;> obtain ⟨x, -, rfl⟩ := mem_image.1 h
  · exact ⟨singleton_nonempty x, hc x⟩
  · exact ⟨hc x, by rw [compl_compl]; exact singleton_nonempty x⟩

/-- On at least two taxa, the sides of the star tree are the singletons and their complements. -/
theorem mem_starTree_of_two_le (hS : 2 ≤ Fintype.card S) {A : Finset S} :
    A ∈ starTree S ↔ ∃ x, A = {x} ∨ A = {x}ᶜ := by
  rw [starTree_eq_of_two_le hS]
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨x, Or.inr rfl⟩
  · rintro ⟨x, rfl | rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

end Phylogenetics
