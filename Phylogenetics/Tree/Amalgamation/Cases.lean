module

public import Phylogenetics.Tree.Splits

/-!
# Divide and conquer on quartets: the four cases of a quartet after a split

The divide step of Quartet MaxCut (Snir, Rao 2010) splits the taxa in two, `E` and `F = Eᶜ`. A
quartet tree `A, B | C, D` is then in one of four cases (Snir, Rao 2010, Section 2.2; Han, Molloy
2023, Supplemental Materials, Section 1):

* `Satisfied`: its two cherries are on the two sides;
* `Violated`: each side holds one taxon of each cherry;
* `Unaffected`: its four taxa are on one side;
* `Deferred`: three of its taxa are on one side.

`quartet_cases`: each quartet on four taxa is in exactly one case. `discard`: every tree that has the
split `E | F` displays the satisfied quartets and none of the violated ones, so that the divide step
decides them. `eq_of_card_le_three`: there is one unrooted tree on three taxa or fewer, where the
recursion stops.

## References

* S. Snir, S. Rao, *Quartets MaxCut: A Divide and Conquer Quartets Algorithm*, IEEE/ACM Trans.
  Comput. Biol. Bioinform. 7 (2010) 704–718, Sections 2.2 and 2.5.
* E. Avni, R. Cohen, S. Snir, *Weighted Quartets Phylogenetics*, Syst. Biol. 64 (2015) 233–242.
* Y. Han, E. K. Molloy, *Improving quartet graph construction for scalable and accurate species tree
  estimation from gene trees*, Genome Res. 33 (2023) 1123–1134, Supplemental Materials, Section 1.
-/

@[expose] public section

namespace Phylogenetics.Amalgamation

open Finset

section Cases

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The quartet `A, B | C, D` is *satisfied* by the bipartition `E | F` (`F = Eᶜ`): `A, B ∈ E` and
`C, D ∈ F`, or the reverse. -/
def Satisfied (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ B ∈ E ∧ C ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ B ∈ Eᶜ ∧ C ∈ E ∧ D ∈ E)

/-- The quartet `A, B | C, D` is *violated* by `E | F`: `A, C ∈ E` and `B, D ∈ F`, or `A, D ∈ E`
and `B, C ∈ F`, or the reverse of either. -/
def Violated (E : Finset L) (A B C D : L) : Prop :=
  (A ∈ E ∧ C ∈ E ∧ B ∈ Eᶜ ∧ D ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ C ∈ Eᶜ ∧ B ∈ E ∧ D ∈ E) ∨
    (A ∈ E ∧ D ∈ E ∧ B ∈ Eᶜ ∧ C ∈ Eᶜ) ∨ (A ∈ Eᶜ ∧ D ∈ Eᶜ ∧ B ∈ E ∧ C ∈ E)

/-- The quartet `A, B | C, D` is *unaffected* by `E | F`: `|{A, B, C, D} ∩ E| = 4` or
`|{A, B, C, D} ∩ F| = 4`. -/
def Unaffected (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 4 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 4

/-- The quartet `A, B | C, D` is *deferred* by `E | F`: `|{A, B, C, D} ∩ E| = 3` or
`|{A, B, C, D} ∩ F| = 3`. -/
def Deferred (E : Finset L) (A B C D : L) : Prop :=
  (({A, B, C, D} : Finset L) ∩ E).card = 3 ∨ (({A, B, C, D} : Finset L) ∩ Eᶜ).card = 3

/-- A quartet on four labels is in exactly one of the four cases (Snir, Rao 2010, Section 2.2). -/
theorem quartet_cases (E : Finset L) {A B C D : L}
    (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D ∨ Violated E A B C D ∨ Unaffected E A B C D ∨ Deferred E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Violated E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Unaffected E A B C D) ∧
      ¬ (Satisfied E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Violated E A B C D ∧ Unaffected E A B C D) ∧
      ¬ (Violated E A B C D ∧ Deferred E A B C D) ∧
      ¬ (Unaffected E A B C D ∧ Deferred E A B C D) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h4
  have hcount : ∀ F : Finset L, (({A, B, C, D} : Finset L) ∩ F).card =
      (if A ∈ F then 1 else 0) + (if B ∈ F then 1 else 0) + (if C ∈ F then 1 else 0) +
        (if D ∈ F then 1 else 0) := by
    intro F
    rw [← filter_mem_eq_inter, card_filter, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_insert (by simp [hcd]), sum_singleton]
    ring
  unfold Satisfied Violated Unaffected Deferred
  rw [hcount, hcount]
  simp only [mem_compl]
  by_cases hA : A ∈ E <;> by_cases hB : B ∈ E <;> by_cases hC : C ∈ E <;> by_cases hD : D ∈ E <;>
    simp [hA, hB, hC, hD]

omit [Fintype L] in
/-- A side `X` traces the cherry `{a, b}` on four distinct labels `a, b, c, d` exactly when it
contains `a` and `b` but neither `c` nor `d`. -/
private theorem inter_eq_pair_iff {X : Finset L} {a b c d : L}
    (h4 : ({a, b, c, d} : Finset L).card = 4) :
    X ∩ {a, b, c, d} = {a, b} ↔ a ∈ X ∧ b ∈ X ∧ c ∉ X ∧ d ∉ X := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h4
  constructor
  · intro h
    have hm : ∀ x, x ∈ X ∩ {a, b, c, d} ↔ x ∈ ({a, b} : Finset L) := fun x => by rw [h]
    simp only [mem_inter, mem_insert, mem_singleton] at hm
    refine ⟨((hm a).2 (Or.inl rfl)).1, ((hm b).2 (Or.inr rfl)).1, fun hc => ?_, fun hd => ?_⟩
    · rcases (hm c).1 ⟨hc, by simp⟩ with h' | h' <;> simp_all
    · rcases (hm d).1 ⟨hd, by simp⟩ with h' | h' <;> simp_all
  · rintro ⟨ha, hb, hc, hd⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hc
      · exact absurd hx hd
    · rintro (rfl | rfl)
      · simp [ha]
      · simp [hb]

omit [Fintype L] in
/-- A side `X` traces the cherry `{c, d}` on four distinct labels `a, b, c, d` exactly when it
contains `c` and `d` but neither `a` nor `b`. -/
private theorem inter_eq_pair_iff' {X : Finset L} {a b c d : L}
    (h4 : ({a, b, c, d} : Finset L).card = 4) :
    X ∩ {a, b, c, d} = {c, d} ↔ c ∈ X ∧ d ∈ X ∧ a ∉ X ∧ b ∉ X := by
  have he : ({a, b, c, d} : Finset L) = {c, d, a, b} := by ext x; simp; tauto
  rw [he] at h4 ⊢
  exact inter_eq_pair_iff h4

/-- Every tree that has the split `E | F` displays the satisfied quartets and none of the violated
ones: the divide step decides them, whatever the later steps do (Snir, Rao 2010, Section 2.5; Han,
Molloy 2023, Supplemental Materials, Section 1). -/
theorem discard {T : Finset (Finset L)} (hT : IsUnrootedTree T) {E : Finset L} (hE : E ∈ T)
    {A B C D : L} (h4 : ({A, B, C, D} : Finset L).card = 4) :
    (Satisfied E A B C D → Displays T (quartetTree A B C D h4)) ∧
      (Violated E A B C D → ¬ Displays T (quartetTree A B C D h4)) := by
  unfold Satisfied Violated
  simp only [mem_compl]
  refine ⟨fun hs => ⟨E, hE, ?_⟩, fun hv ⟨X, hX, hXs⟩ => ?_⟩
  · rw [quartetTree_val, quartetTree_taxa, mem_insert, mem_singleton, inter_eq_pair_iff h4,
      inter_eq_pair_iff' h4]
    tauto
  · rw [quartetTree_val, quartetTree_taxa, mem_insert, mem_singleton, inter_eq_pair_iff h4,
      inter_eq_pair_iff' h4] at hXs
    -- The side `X` traces `A, B | C, D` and the side `E` traces `A, C | B, D` or `A, D | B, C`:
    -- the two sides are incompatible.
    have hc : (∀ x, x ∈ X → x ∈ E) ∨ (∀ x, x ∈ E → x ∈ X) ∨ (∀ x, x ∈ X → x ∉ E) ∨
        (∀ x, x ∈ X ∨ x ∈ E) := by
      rcases hT.compatible hX hE with h | h | h | h
      · exact Or.inl fun x hx => h hx
      · exact Or.inr (Or.inl fun x hx => h hx)
      · exact Or.inr (Or.inr (Or.inl fun x hx => disjoint_left.1 h hx))
      · exact Or.inr (Or.inr (Or.inr fun x => mem_union.1 (h ▸ mem_univ x)))
    rcases hc with h | h | h | h <;>
      have hA := h A <;> have hB := h B <;> have hC := h C <;> have hD := h D <;> tauto

/-- On three or fewer taxa there is only one unrooted tree, where the recursion of the divide step
stops. -/
theorem eq_of_card_le_three (hL : Fintype.card L ≤ 3) {T T' : Finset (Finset L)}
    (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') : T = T' := by
  -- On at most three labels, every nonempty proper subset is a singleton or the complement of
  -- one, so a tree has all of them as sides.
  have key : ∀ {T : Finset (Finset L)}, IsUnrootedTree T → ∀ A : Finset L,
      A ∈ T ↔ A.Nonempty ∧ Aᶜ.Nonempty := by
    intro T hT A
    refine ⟨fun hA => ⟨hT.nonempty_of_mem hA, hT.nonempty_of_mem (hT.compl_mem hA)⟩, ?_⟩
    rintro ⟨h1, h2⟩
    have c1 := card_pos.2 h1
    have c2 := card_pos.2 h2
    have hc := card_compl A
    have hSF := hT.isSplitFamily (by omega)
    by_cases hA : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA
      exact hSF.singleton_mem x
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show Aᶜ.card = 1 by omega)
      have := hSF.compl_mem _ (hSF.singleton_mem x)
      rwa [← hx, compl_compl] at this
  ext A
  rw [key hT, key hT']

end Cases

end Phylogenetics.Amalgamation
