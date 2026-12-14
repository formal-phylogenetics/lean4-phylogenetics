module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Detach

/-!
# Divide and conquer on quartets: subproblems with an artificial taxon, and the join

After the divide step splits the taxa `S` into `E` and `Eᶜ`, each side is solved as a subproblem on
its own taxa and one artificial taxon that stands for the other side (Snir, Rao 2010, Section 2.5,
steps 4-5 of QMC; Han, Molloy 2023, Supplemental Materials, Section 1). Here the subproblem on `E`
has the taxa `Option E`: `some x` for `x ∈ E`, and `none` for the artificial taxon.

* `toSide E x`: the taxon of the subproblem on `E` that stands for the species `x`.
* `liftSide E A`: a side of a tree of the subproblem, read on the species.
* `conquer E T₁ T₂`: the trees of the two subproblems joined at their artificial taxa (step 5 of
  QMC: remove the two artificial taxa and join their pendant edges into one edge).
* `conquer_spec`: the join is an unrooted tree on all the species, with the split `E | Eᶜ`, binary
  when both trees are.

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


section Conquer

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A side of a split of the tree of the subproblem on `E`, whose taxa are the species of `E` and an
artificial taxon (`none`) standing for the other species, lifted to the species: a species of `E`
is on the side when its leaf is, and a species outside `E` when the artificial taxon is. -/
def liftSide (E : Finset S) (A : Finset (Option E)) : Finset S :=
  univ.filter fun x => if hx : x ∈ E then some ⟨x, hx⟩ ∈ A else none ∈ A

/-- The taxon of the subproblem on `F` that stands for the species `x`: its leaf when `x ∈ F`, the
artificial taxon otherwise. -/
def toSide (F : Finset S) (x : S) : Option F :=
  if hx : x ∈ F then some ⟨x, hx⟩ else none

/-- A species is on a lifted side exactly when the taxon standing for it is on the side. -/
theorem mem_liftSide {F : Finset S} {A : Finset (Option F)} {x : S} :
    x ∈ liftSide F A ↔ toSide F x ∈ A := by
  unfold liftSide toSide
  by_cases hx : x ∈ F <;> simp [hx]

omit [Fintype S] in
theorem toSide_of_mem {F : Finset S} {x : S} (hx : x ∈ F) : toSide F x = some ⟨x, hx⟩ := by
  simp [toSide, hx]

omit [Fintype S] in
theorem toSide_of_not_mem {F : Finset S} {x : S} (hx : x ∉ F) : toSide F x = none := by
  simp [toSide, hx]

omit [Fintype S] in
theorem toSide_eq_some {F : Finset S} {x : S} {z : F} : toSide F x = some z ↔ x = z.1 := by
  by_cases hx : x ∈ F
  · rw [toSide_of_mem hx, Option.some_inj, Subtype.ext_iff]
  · rw [toSide_of_not_mem hx]
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact hx z.2

omit [Fintype S] in
theorem toSide_eq_none {F : Finset S} {x : S} : toSide F x = none ↔ x ∉ F := by
  by_cases hx : x ∈ F
  · simp [toSide_of_mem hx, hx]
  · simp [toSide_of_not_mem hx, hx]

/-- Lifting commutes with complements. -/
theorem liftSide_compl (F : Finset S) (A : Finset (Option F)) :
    liftSide F Aᶜ = (liftSide F A)ᶜ := by
  ext x
  simp [mem_liftSide]

/-- The leaf of a species lifts to the species. -/
private theorem liftSide_singleton (F : Finset S) (z : F) : liftSide F {some z} = {z.1} := by
  ext x
  simp [mem_liftSide, toSide_eq_some]

/-- The side of the pendant edge of the artificial taxon away from it lifts to the species of the
subproblem. -/
private theorem liftSide_compl_none (F : Finset S) : liftSide F {none}ᶜ = F := by
  ext x
  simp [mem_liftSide, toSide_eq_none]

/-- A nonempty side lifts to a nonempty side when the artificial taxon stands for some species. -/
private theorem liftSide_nonempty {F : Finset S} (hF : Fᶜ.Nonempty) {A : Finset (Option F)}
    (hA : A.Nonempty) : (liftSide F A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  cases a with
  | none =>
    obtain ⟨y, hy⟩ := hF
    exact ⟨y, mem_liftSide.2 (by rwa [toSide_of_not_mem (mem_compl.1 hy)])⟩
  | some z =>
    exact ⟨z.1, mem_liftSide.2 (by rwa [toSide_of_mem z.2])⟩

/-- Lifting the sides of one tree keeps them compatible. -/
private theorem liftSide_compatible {F : Finset S} {A B : Finset (Option F)}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    liftSide F A ⊆ liftSide F B ∨ liftSide F B ⊆ liftSide F A ∨
      Disjoint (liftSide F A) (liftSide F B) ∨ liftSide F A ∪ liftSide F B = univ := by
  rcases h with h | h | h | h
  · exact Or.inl fun x hx => mem_liftSide.2 (h (mem_liftSide.1 hx))
  · exact Or.inr (Or.inl fun x hx => mem_liftSide.2 (h (mem_liftSide.1 hx)))
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hA hB =>
      disjoint_left.1 h (mem_liftSide.1 hA) (mem_liftSide.1 hB))))
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    have : toSide F x ∈ A ∪ B := h ▸ mem_univ _
    rcases mem_union.1 this with h' | h'
    · exact mem_union_left _ (mem_liftSide.2 h')
    · exact mem_union_right _ (mem_liftSide.2 h')

/-- A side of the tree on `E` and a side of the tree on `Eᶜ` lift to compatible sides: a side
without the artificial taxon lifts into its subproblem, and a side with it lifts to a superset of
the other subproblem. -/
private theorem liftSide_compatible_mixed {E : Finset S} (A : Finset (Option E))
    (B : Finset (Option (Eᶜ : Finset S))) :
    liftSide E A ⊆ liftSide Eᶜ B ∨ liftSide Eᶜ B ⊆ liftSide E A ∨
      Disjoint (liftSide E A) (liftSide Eᶜ B) ∨ liftSide E A ∪ liftSide Eᶜ B = univ := by
  have h1 : ∀ x, x ∈ E → toSide Eᶜ x = none := fun x hx => toSide_of_not_mem (by simpa using hx)
  have h2 : ∀ x, x ∉ E → toSide E x = none := fun x hx => toSide_of_not_mem hx
  by_cases hA : none ∈ A <;> by_cases hB : none ∈ B
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ E
    · exact mem_union_right _ (mem_liftSide.2 (by rw [h1 x hx]; exact hB))
    · exact mem_union_left _ (mem_liftSide.2 (by rw [h2 x hx]; exact hA))
  · refine Or.inr (Or.inl fun x hx => ?_)
    have hxE : x ∉ E := by
      intro hxE
      have := mem_liftSide.1 hx
      rw [h1 x hxE] at this
      exact hB this
    exact mem_liftSide.2 (by rw [h2 x hxE]; exact hA)
  · refine Or.inl fun x hx => ?_
    have hxE : x ∈ E := by
      by_contra hxE
      have := mem_liftSide.1 hx
      rw [h2 x hxE] at this
      exact hA this
    exact mem_liftSide.2 (by rw [h1 x hxE]; exact hB)
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxA hxB => ?_)))
    by_cases hx : x ∈ E
    · have := mem_liftSide.1 hxB
      rw [h1 x hx] at this
      exact hB this
    · have := mem_liftSide.1 hxA
      rw [h2 x hx] at this
      exact hA this

omit [Fintype S] in
/-- The tree of a subproblem on a nonempty set of species, with its artificial taxon, has at least
two taxa. -/
private theorem isSplitFamily_of_nonempty {F : Finset S} (hF : F.Nonempty)
    {T : Finset (Finset (Option F))} (hT : IsUnrootedTree T) : IsSplitFamily T :=
  hT.isSplitFamily (by
    rw [Fintype.card_option, Fintype.card_coe]
    have := card_pos.2 hF
    omega)

/-- A binary tree of the subproblem on `F` resolves, once lifted, every four species with at most
one outside `F`: the taxa standing for them are distinct, and the side resolving these taxa lifts to
a side resolving the species. -/
private theorem displays_liftSide {F : Finset S} {T : Finset (Finset (Option F))}
    (hT : IsBinaryTree T) {q : Finset S} (hq : q.card = 4) (h1 : (q \ F).card ≤ 1) :
    ∃ s ∈ treesOn q, Displays (T.image (liftSide F)) s := by
  have hinj : Set.InjOn (toSide F) q := by
    intro x hx y hy hxy
    by_cases hxF : x ∈ F
    · rw [toSide_of_mem hxF] at hxy
      exact (toSide_eq_some.1 hxy.symm).symm
    · by_cases hyF : y ∈ F
      · rw [toSide_of_mem hyF] at hxy
        exact toSide_eq_some.1 hxy
      · exact card_le_one.1 h1 x (mem_sdiff.2 ⟨hx, hxF⟩) y (mem_sdiff.2 ⟨hy, hyF⟩)
  have hq' : (q.image (toSide F)).card = 4 := by rw [card_image_of_injOn hinj, hq]
  obtain ⟨s, hs, A, hA, hAs⟩ := hT.exists_displays hq'
  rw [mem_treesOn.1 hs] at hAs
  have h2 : (A ∩ q.image (toSide F)).card = 2 := s.card_of_mem hAs
  have himage : (liftSide F A ∩ q).image (toSide F) = A ∩ q.image (toSide F) := by
    ext y
    simp only [mem_image, mem_inter, mem_liftSide]
    constructor
    · rintro ⟨x, ⟨hxA, hxq⟩, rfl⟩
      exact ⟨hxA, x, hxq, rfl⟩
    · rintro ⟨hyA, x, hxq, rfl⟩
      exact ⟨x, ⟨hyA, hxq⟩, rfl⟩
  have h2' : (liftSide F A ∩ q).card = 2 := by
    rw [← h2, ← himage, card_image_of_injOn (hinj.mono (coe_subset.2 inter_subset_right))]
  exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hq inter_subset_right h2'),
    displays_quartetOfCherry (mem_image_of_mem _ hA) hq h2'⟩

/-- The conquer step: the trees `T₁` of the subproblem on `E` and `T₂` of the subproblem on `Eᶜ`,
connected at their artificial taxa. -/
def conquer (E : Finset S) (T₁ : Finset (Finset (Option E)))
    (T₂ : Finset (Finset (Option (Eᶜ : Finset S)))) : Finset (Finset S) :=
  T₁.image (liftSide E) ∪ T₂.image (liftSide Eᶜ)

/-- Joining the trees of two complementary subproblems at their artificial taxa gives an unrooted
tree on all the species, with the split `E | Eᶜ`, binary when both are (Snir, Rao 2010, Section 2.5,
step 5 of QMC). -/
theorem conquer_spec {E : Finset S} (hE : E.Nonempty) (hF : Eᶜ.Nonempty)
    {T₁ : Finset (Finset (Option E))} {T₂ : Finset (Finset (Option (Eᶜ : Finset S)))}
    (h₁ : IsUnrootedTree T₁) (h₂ : IsUnrootedTree T₂) :
    IsUnrootedTree (conquer E T₁ T₂) ∧ E ∈ conquer E T₁ T₂ ∧
      (IsBinaryTree T₁ → IsBinaryTree T₂ → IsBinaryTree (conquer E T₁ T₂)) := by
  have hS₁ := isSplitFamily_of_nonempty hE h₁
  have hS₂ := isSplitFamily_of_nonempty hF h₂
  have hFc : (Eᶜ)ᶜ.Nonempty := by rwa [compl_compl]
  -- The pendant edge of the artificial taxon of `T₁` lifts to `E | Eᶜ`.
  have hEmem : E ∈ conquer E T₁ T₂ :=
    mem_union_left _ (mem_image.2
      ⟨{none}ᶜ, hS₁.compl_mem _ (hS₁.singleton_mem none), liftSide_compl_none E⟩)
  have hX : 2 ≤ Fintype.card S := by
    have := card_pos.2 hE
    have := card_pos.2 hF
    have := card_compl E
    have := card_le_univ E
    omega
  have hU : IsUnrootedTree (conquer E T₁ T₂) := by
    refine (isUnrootedTree_iff hX _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · exact liftSide_nonempty hF (hS₁.nonempty B hB)
      · exact liftSide_nonempty hFc (hS₂.nonempty B hB)
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · rw [← liftSide_compl]
        exact liftSide_nonempty hF (hS₁.compl_nonempty B hB)
      · rw [← liftSide_compl]
        exact liftSide_nonempty hFc (hS₂.compl_nonempty B hB)
    · intro A hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      · rw [← liftSide_compl]
        exact mem_union_left _ (mem_image_of_mem _ (hS₁.compl_mem B hB))
      · rw [← liftSide_compl]
        exact mem_union_right _ (mem_image_of_mem _ (hS₂.compl_mem B hB))
    · intro x
      by_cases hx : x ∈ E
      · exact mem_union_left _ (mem_image.2
          ⟨{some ⟨x, hx⟩}, hS₁.singleton_mem _, liftSide_singleton E ⟨x, hx⟩⟩)
      · exact mem_union_right _ (mem_image.2 ⟨{some ⟨x, mem_compl.2 hx⟩}, hS₂.singleton_mem _,
          liftSide_singleton Eᶜ ⟨x, mem_compl.2 hx⟩⟩)
    · intro A hA B hB
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨A', hA', rfl⟩ := mem_image.1 hA <;>
        rcases mem_union.1 hB with hB | hB <;> obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      · exact liftSide_compatible (hS₁.compatible A' hA' B' hB')
      · exact liftSide_compatible_mixed A' B'
      · exact compatible_symm (liftSide_compatible_mixed B' A')
      · exact liftSide_compatible (hS₂.compatible A' hA' B' hB')
  refine ⟨hU, hEmem, fun hb₁ hb₂ => isBinaryTree_of_forall_displays hU fun q hq => ?_⟩
  -- Four species with at most one outside `E` are resolved by `T₁`, with at most one in `E` by
  -- `T₂`, and two in `E` and two outside by `E | Eᶜ`.
  by_cases hq₁ : (q \ E).card ≤ 1
  · obtain ⟨s, hs, hd⟩ := displays_liftSide hb₁ hq hq₁
    exact ⟨s, hs, hd.mono subset_union_left⟩
  by_cases hq₂ : (q \ Eᶜ).card ≤ 1
  · obtain ⟨s, hs, hd⟩ := displays_liftSide hb₂ hq hq₂
    exact ⟨s, hs, hd.mono subset_union_right⟩
  have h2 : (E ∩ q).card = 2 := by
    have he : q \ Eᶜ = q ∩ E := by
      ext x
      simp
    rw [he] at hq₂
    have := card_sdiff_add_card_inter q E
    rw [inter_comm]
    omega
  exact ⟨_, mem_treesOn.2 (quartetOfCherry_taxa _ _ hq inter_subset_right h2),
    displays_quartetOfCherry hEmem hq h2⟩

end Conquer


section Lift

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
/-- The taxa of the subproblem on `F` that stand for species with at most one outside `F` are
distinct. -/
theorem toSide_injOn {F q : Finset S} (h1 : (q \ F).card ≤ 1) : Set.InjOn (toSide F) q := by
  intro x hx y hy hxy
  by_cases hxF : x ∈ F
  · rw [toSide_of_mem hxF] at hxy
    exact (toSide_eq_some.1 hxy.symm).symm
  · by_cases hyF : y ∈ F
    · rw [toSide_of_mem hyF] at hxy
      exact toSide_eq_some.1 hxy
    · exact card_le_one.1 h1 x (mem_sdiff.2 ⟨hx, hxF⟩) y (mem_sdiff.2 ⟨hy, hyF⟩)

/-- The quartet tree `r` of the subproblem on `F` is the quartet tree `q` on the species, read in the
subproblem: each taxon of its cherries replaced by the taxon standing for it, the artificial one for
a species outside `F`. Step 4 of QMC (Snir, Rao 2010, Section 2.5) passes to the subproblem on a part
the quartets inside the part, and the deferred quartets with three taxa in it, read this way. -/
def IsLift (F : Finset S) (r : QuartetTree (Option F)) (q : QuartetTree S) : Prop :=
  r.val = q.val.image (Finset.image (toSide F))

omit [Fintype S] in
/-- The taxa of a quartet tree read in a subproblem. -/
theorem IsLift.taxa {F : Finset S} {r : QuartetTree (Option F)} {q : QuartetTree S}
    (h : IsLift F r q) : r.taxa = q.taxa.image (toSide F) := by
  unfold QuartetTree.taxa
  rw [h]
  ext z
  rw [Finset.mem_sup, Finset.mem_image]
  constructor
  · rintro ⟨D, hD, hz⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨x, Finset.mem_sup.2 ⟨B, hB, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, hxB⟩ := Finset.mem_sup.1 hx
    exact ⟨B.image (toSide F), Finset.mem_image_of_mem _ hB, Finset.mem_image_of_mem _ hxB⟩

omit [Fintype S] in
/-- A quartet tree with at most one taxon outside `F` reads as a quartet tree of the subproblem on
`F`. -/
theorem exists_isLift {F : Finset S} (q : QuartetTree S) (h1 : (q.taxa \ F).card ≤ 1) :
    ∃ r : QuartetTree (Option F), IsLift F r q := by
  obtain ⟨B, C, hq, hB, hC, hBC, ht⟩ := q.exists_eq_pair
  have hinj := toSide_injOn h1
  have hBt : B ⊆ q.taxa := ht ▸ subset_union_left
  have hCt : C ⊆ q.taxa := ht ▸ subset_union_right
  have hB' : (B.image (toSide F)).card = 2 := by
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 hBt)), hB]
  have hC' : (C.image (toSide F)).card = 2 := by
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 hCt)), hC]
  have hdis : Disjoint (B.image (toSide F)) (C.image (toSide F)) := by
    rw [disjoint_left]
    intro z hzB hzC
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hzB
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hzC
    have hxy := hinj (hCt hy) (hBt hx) hyx
    exact disjoint_left.1 hBC hx (hxy ▸ hy)
  have hne : B.image (toSide F) ≠ C.image (toSide F) := by
    intro h
    rw [h, disjoint_self_iff_empty] at hdis
    rw [hdis, card_empty] at hC'
    omega
  refine ⟨⟨{B.image (toSide F), C.image (toSide F)}, card_pair hne, ?_, ?_⟩, ?_⟩
  · intro D hD
    rcases mem_insert.1 hD with rfl | hD
    · exact hB'
    · rw [mem_singleton.1 hD]
      exact hC'
  · intro D hD D' hD' hDD'
    rcases mem_insert.1 hD with rfl | hD <;> rcases mem_insert.1 hD' with rfl | hD'
    · exact absurd rfl hDD'
    · rw [mem_singleton.1 hD']
      exact hdis
    · rw [mem_singleton.1 hD]
      exact hdis.symm
    · rw [mem_singleton.1 hD, mem_singleton.1 hD'] at hDD'
      exact absurd rfl hDD'
  · show _ = _
    rw [hq, image_insert, image_singleton]

/-- A tree of the subproblem on `F` that displays the reading of `q` displays `q` once its sides are
lifted to the species. -/
theorem displays_image_liftSide {F : Finset S} {T : Finset (Finset (Option F))}
    {r : QuartetTree (Option F)} {q : QuartetTree S} (h1 : (q.taxa \ F).card ≤ 1)
    (hr : IsLift F r q) (hd : Displays T r) : Displays (T.image (liftSide F)) q := by
  obtain ⟨A, hA, hAr⟩ := hd
  refine ⟨liftSide F A, mem_image_of_mem _ hA, ?_⟩
  rw [hr.taxa] at hAr
  have hAr' : A ∩ q.taxa.image (toSide F) ∈ q.val.image (Finset.image (toSide F)) := hr ▸ hAr
  obtain ⟨B, hB, hBA⟩ := mem_image.1 hAr'
  have hinj := toSide_injOn h1
  have hBt := q.subset_taxa hB
  have hlift : liftSide F A ∩ q.taxa = B := by
    ext x
    simp only [mem_inter, mem_liftSide]
    constructor
    · rintro ⟨hxA, hxq⟩
      have hx : toSide F x ∈ B.image (toSide F) := by
        rw [hBA]
        exact mem_inter.2 ⟨hxA, mem_image_of_mem _ hxq⟩
      obtain ⟨y, hyB, hyx⟩ := mem_image.1 hx
      exact (hinj (hBt hyB) hxq hyx) ▸ hyB
    · intro hxB
      have hx : toSide F x ∈ A ∩ q.taxa.image (toSide F) := hBA ▸ mem_image_of_mem _ hxB
      exact ⟨(mem_inter.1 hx).1, hBt hxB⟩
  rw [hlift]
  exact hB

/-- The join displays every quartet tree with at most one taxon outside `E` whose reading the tree
of the subproblem on `E` displays: a quartet inside `E`, or deferred with three taxa in `E`. -/
theorem displays_conquer_left {E : Finset S} {T₁ : Finset (Finset (Option E))}
    (T₂ : Finset (Finset (Option (Eᶜ : Finset S)))) {r : QuartetTree (Option E)}
    {q : QuartetTree S} (h1 : (q.taxa \ E).card ≤ 1) (hr : IsLift E r q) (hd : Displays T₁ r) :
    Displays (conquer E T₁ T₂) q :=
  (displays_image_liftSide h1 hr hd).mono subset_union_left

/-- The join displays every quartet tree with at most one taxon in `E` whose reading the tree of the
subproblem on `Eᶜ` displays. -/
theorem displays_conquer_right {E : Finset S} (T₁ : Finset (Finset (Option E)))
    {T₂ : Finset (Finset (Option (Eᶜ : Finset S)))} {r : QuartetTree (Option (Eᶜ : Finset S))}
    {q : QuartetTree S} (h1 : (q.taxa \ Eᶜ).card ≤ 1) (hr : IsLift Eᶜ r q) (hd : Displays T₂ r) :
    Displays (conquer E T₁ T₂) q :=
  (displays_image_liftSide h1 hr hd).mono subset_union_right

end Lift

section Star

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The tree of depth one on the taxa `S`, all of them sister taxa: its splits are its pendant
edges (step 2 of QMC, Snir, Rao 2010, Section 2.5). -/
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
    have huniv : (univ : Finset S) = {x} := eq_singleton_iff_unique_mem.2 ⟨mem_univ x, fun y _ => hx y⟩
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

end Star

end Phylogenetics.Amalgamation
