module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Hierarchy.Counts

/-!
# Nearest neighbor interchanges

An internal edge of a binary unrooted tree has four subtrees around it, with taxa `A`, `B` at one
end and `C`, `D` at the other, and splits the taxa as `A ∪ B | C ∪ D`. A nearest neighbor
interchange exchanges two subtrees across the edge, here `B` and `C`, so that the split becomes
`A ∪ C | B ∪ D`; the other splits are unchanged. The trees are given by the sides of their splits
(`Phylogenetics.Tree.Defs`).

## Main results

* `IsNNIQuad T A B C D`: the four subtrees around an internal edge of `T`;
* `nni T A B C D`, `IsNNI T T'`, `nniNeighbors T`: the move, the relation of trees one move apart,
  and the trees one move away from `T` (`mem_nniNeighbors`);
* `IsBinaryTree.nni`, `IsNNI.isBinaryTree`, `IsBinaryTree.of_mem_nniNeighbors`: a move turns a
  binary tree into a binary tree;
* `IsNNIQuad.nni_ne`: a move changes a binary tree.

## Sources

From lean4-aster (`Aster/Search/NNI.lean`, in the namespace `Aster`),
<https://github.com/formal-phylogenetics>. `nniNeighbors` follows lean4-astral-pro2
(`AstralPro2/Search/NNI.lean`), which parametrizes a move by three of the four subtrees.

## References

* D. F. Robinson, *Comparison of labeled trees with valency three*, J. Combin. Theory Ser. B 11
  (1971) 105–113.
* J. Felsenstein, *Inferring Phylogenies*, Sinauer (2004), Chapter 4.
-/

@[expose] public noncomputable section

namespace Phylogenetics

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The move -/

/-- The four subtrees around an internal edge of the tree `T`: sides `A`, `B`, `C`, `D` of `T`,
pairwise disjoint and covering the taxa, with `A ∪ B` a side of `T`. The edge splits the taxa as
`A ∪ B | C ∪ D`, with the subtrees `A`, `B` at one end and `C`, `D` at the other. -/
structure IsNNIQuad (T : Finset (Finset X)) (A B C D : Finset X) : Prop where
  mem_A : A ∈ T
  mem_B : B ∈ T
  mem_C : C ∈ T
  mem_D : D ∈ T
  mem_AB : A ∪ B ∈ T
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_AD : Disjoint A D
  disjoint_BC : Disjoint B C
  disjoint_BD : Disjoint B D
  disjoint_CD : Disjoint C D
  cover : A ∪ B ∪ C ∪ D = univ

/-- The nearest neighbor interchange exchanging `B` and `C` across the edge `A ∪ B | C ∪ D`: that
split is replaced by `A ∪ C | B ∪ D`. -/
def nni (T : Finset (Finset X)) (A B C D : Finset X) : Finset (Finset X) :=
  insert (A ∪ C) (insert (B ∪ D) ((T.erase (A ∪ B)).erase (C ∪ D)))

/-- `T'` is one nearest neighbor interchange away from `T`. -/
def IsNNI (T T' : Finset (Finset X)) : Prop :=
  ∃ A B C D, IsNNIQuad T A B C D ∧ T' = nni T A B C D

/-- The trees one nearest neighbor interchange away from `T`. -/
def nniNeighbors (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t => IsNNIQuad T t.1 t.2.1 t.2.2.1 t.2.2.2).image
    fun t => nni T t.1 t.2.1 t.2.2.1 t.2.2.2

omit [Fintype X] in
/-- The sides after the move: `A ∪ C`, `B ∪ D`, and the sides of `T` other than `A ∪ B` and
`C ∪ D`. -/
theorem mem_nni {T : Finset (Finset X)} {A B C D S : Finset X} :
    S ∈ nni T A B C D ↔ S = A ∪ C ∨ S = B ∪ D ∨ (S ∈ T ∧ S ≠ A ∪ B ∧ S ≠ C ∪ D) := by
  simp only [nni, mem_insert, mem_erase]
  tauto

theorem mem_nniNeighbors {T T' : Finset (Finset X)} : T' ∈ nniNeighbors T ↔ IsNNI T T' := by
  simp only [nniNeighbors, mem_image, mem_filter, mem_product, Prod.exists, IsNNI]
  constructor
  · rintro ⟨A, B, C, D, ⟨-, h⟩, rfl⟩
    exact ⟨A, B, C, D, h, rfl⟩
  · rintro ⟨A, B, C, D, h, rfl⟩
    exact ⟨A, B, C, D, ⟨⟨h.mem_A, h.mem_B, h.mem_C, h.mem_D⟩, h⟩, rfl⟩

/-! ### Binary trees through their sides -/

/-- A split family in which every side with at least two taxa is the disjoint union of two sides is
a binary tree: its rooting at a taxon is a binary hierarchy. -/
private theorem isBinaryTree_of_exists_split {T : Finset (Finset X)} (hT : IsSplitFamily T) (r : X)
    (h : ∀ S ∈ T, 2 ≤ #S → ∃ P ∈ T, ∃ Q ∈ T, Disjoint P Q ∧ P ∪ Q = S) : IsBinaryTree T := by
  refine isBinaryTree_iff.2 ⟨rootedAt T r, ⟨rootedAt_isHierarchy hT r, fun S hS h2 => ?_⟩,
    unroot_rootedAt hT r⟩
  rcases mem_rootedAt.1 hS with rfl | rfl | ⟨hS, hrS⟩
  · exact ⟨{r}, mem_rootedAt.2 (Or.inr (Or.inl rfl)), {r}ᶜ,
      mem_rootedAt.2 (Or.inr (Or.inr ⟨hT.compl_mem _ (hT.singleton_mem r), by simp⟩)),
      disjoint_compl_right, union_compl _⟩
  · rw [card_singleton] at h2
    omega
  · obtain ⟨P, hP, Q, hQ, hPQ, rfl⟩ := h S hS h2
    exact ⟨P, mem_rootedAt.2 (Or.inr (Or.inr ⟨hP, fun hr => hrS (mem_union_left _ hr)⟩)), Q,
      mem_rootedAt.2 (Or.inr (Or.inr ⟨hQ, fun hr => hrS (mem_union_right _ hr)⟩)), hPQ, rfl⟩

/-! ### Compatibility -/

/-- Compatibility passes to the complement of the first set. -/
private theorem compat_compl_left {P Q : Finset X}
    (h : P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q ∨ P ∪ Q = univ) :
    Pᶜ ⊆ Q ∨ Q ⊆ Pᶜ ∨ Disjoint Pᶜ Q ∨ Pᶜ ∪ Q = univ := by
  rcases h with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ P
    · exact mem_union_right _ (h hx)
    · exact mem_union_left _ (mem_compl.2 hx)
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxP hxQ => mem_compl.1 hxP (h hxQ))))
  · exact Or.inr (Or.inl fun x hxQ => mem_compl.2 fun hxP => disjoint_left.1 h hxP hxQ)
  · refine Or.inl fun x hx => ?_
    have : x ∈ P ∪ Q := h ▸ mem_univ x
    exact (mem_union.1 this).resolve_left (mem_compl.1 hx)

/-- Compatibility passes to the complement of the second set. -/
private theorem compat_compl_right {P Q : Finset X}
    (h : P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q ∨ P ∪ Q = univ) :
    P ⊆ Qᶜ ∨ Qᶜ ⊆ P ∨ Disjoint P Qᶜ ∨ P ∪ Qᶜ = univ :=
  compatible_symm (compat_compl_left (compatible_symm h))

private theorem compl_eq_of_disjoint_of_union {P Q : Finset X} (hd : Disjoint P Q)
    (hu : P ∪ Q = univ) : Pᶜ = Q := by
  ext x
  rw [mem_compl]
  constructor
  · intro hx
    exact (mem_union.1 (hu ▸ mem_univ x)).resolve_left hx
  · intro hx hxP
    exact disjoint_left.1 hd hxP hx

omit [Fintype X] in
private theorem ne_union_left {Y P Q : Finset X} (hP : P.Nonempty) (h : Disjoint Y P) :
    Y ≠ P ∪ Q := by
  rintro rfl
  obtain ⟨p, hp⟩ := hP
  exact disjoint_left.1 h (mem_union_left _ hp) hp

omit [Fintype X] in
private theorem ne_union_right {Y P Q : Finset X} (hQ : Q.Nonempty) (h : Disjoint Y Q) :
    Y ≠ P ∪ Q := by
  rintro rfl
  obtain ⟨q, hq⟩ := hQ
  exact disjoint_left.1 h (mem_union_right _ hq) hq

/-- A set `S` inside `A ∪ B`, other than `A ∪ B` and compatible with `A` and with `B`, is
compatible with `A ∪ C`, for `C` nonempty and disjoint from `A ∪ B`. -/
private theorem compat_union_of_subset {S A B C : Finset X} (hA : A.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hSA : S ⊆ A ∨ A ⊆ S ∨ Disjoint S A ∨ S ∪ A = univ)
    (hSB : S ⊆ B ∨ B ⊆ S ∨ Disjoint S B ∨ S ∪ B = univ)
    (hS : S ⊆ A ∪ B) (hne : S ≠ A ∪ B) :
    S ⊆ A ∪ C ∨ A ∪ C ⊆ S ∨ Disjoint S (A ∪ C) ∨ S ∪ (A ∪ C) = univ := by
  rcases hSA with h | h | h | h
  · exact Or.inl (h.trans subset_union_left)
  · rcases hSB with h' | h' | h' | h'
    · obtain ⟨a, ha⟩ := hA
      exact absurd (h' (h ha)) (disjoint_left.1 hAB ha)
    · exact absurd (Subset.antisymm hS (union_subset h h')) hne
    · refine Or.inl fun x hx => ?_
      rcases mem_union.1 (hS hx) with h1 | h1
      · exact mem_union_left _ h1
      · exact absurd h1 (disjoint_left.1 h' hx)
    · exfalso
      obtain ⟨c, hc⟩ := hC
      rcases mem_union.1 (h' ▸ mem_univ c : c ∈ S ∪ B) with h1 | h1
      · rcases mem_union.1 (hS h1) with h2 | h2
        · exact disjoint_left.1 hAC h2 hc
        · exact disjoint_left.1 hBC h2 hc
      · exact disjoint_left.1 hBC h1 hc
  · refine Or.inr (Or.inr (Or.inl (disjoint_union_right.2 ⟨h, disjoint_left.2 fun x hx hxC => ?_⟩)))
    rcases mem_union.1 (hS hx) with h1 | h1
    · exact disjoint_left.1 h hx h1
    · exact disjoint_left.1 hBC h1 hxC
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [← union_assoc, h]
    exact univ_subset_iff.1 subset_union_left

/-- The other side of the edge `A ∪ B` is `C ∪ D`. -/
theorem IsNNIQuad.compl_AB {T : Finset (Finset X)} {A B C D : Finset X}
    (h : IsNNIQuad T A B C D) : (A ∪ B)ᶜ = C ∪ D :=
  compl_eq_of_disjoint_of_union
    (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h.disjoint_AC, h.disjoint_AD⟩,
      disjoint_union_right.2 ⟨h.disjoint_BC, h.disjoint_BD⟩⟩)
    (by rw [← h.cover]; ac_rfl)

/-- The other side of the new split `A ∪ C` is `B ∪ D`. -/
theorem IsNNIQuad.compl_AC {T : Finset (Finset X)} {A B C D : Finset X}
    (h : IsNNIQuad T A B C D) : (A ∪ C)ᶜ = B ∪ D :=
  compl_eq_of_disjoint_of_union
    (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h.disjoint_AB, h.disjoint_AD⟩,
      disjoint_union_right.2 ⟨h.disjoint_BC.symm, h.disjoint_CD⟩⟩)
    (by rw [← h.cover]; ac_rfl)

/-- Every side of `T` other than `A ∪ B` and `C ∪ D` is compatible with `A ∪ C`. -/
private theorem IsNNIQuad.compatible {T : Finset (Finset X)} (hT : IsSplitFamily T)
    {A B C D : Finset X} (h : IsNNIQuad T A B C D) {S : Finset X} (hS : S ∈ T)
    (h1 : S ≠ A ∪ B) (h2 : S ≠ C ∪ D) :
    S ⊆ A ∪ C ∨ A ∪ C ⊆ S ∨ Disjoint S (A ∪ C) ∨ S ∪ (A ∪ C) = univ := by
  have hA := hT.nonempty A h.mem_A
  have hC := hT.nonempty C h.mem_C
  have hABc : (A ∪ B)ᶜ = C ∪ D := h.compl_AB
  have hCDc : (C ∪ D)ᶜ = A ∪ B := by rw [← hABc, compl_compl]
  have hSc := hT.compl_mem S hS
  have hCA : C ∪ A = A ∪ C := union_comm C A
  rcases hT.compatible S hS (A ∪ B) h.mem_AB with h' | h' | h' | h'
  · exact compat_union_of_subset hA hC h.disjoint_AB h.disjoint_AC h.disjoint_BC
      (hT.compatible S hS A h.mem_A) (hT.compatible S hS B h.mem_B) h' h1
  · have hsub : Sᶜ ⊆ C ∪ D := by
      rw [← hABc]
      exact compl_subset_compl.2 h'
    have := compat_union_of_subset hC hA h.disjoint_CD h.disjoint_AC.symm h.disjoint_AD.symm
      (hT.compatible _ hSc C h.mem_C) (hT.compatible _ hSc D h.mem_D) hsub
      (fun e => h1 (by rw [← compl_compl S, e, hCDc]))
    rw [hCA] at this
    simpa only [compl_compl] using compat_compl_left this
  · have hsub : S ⊆ C ∪ D := by
      rw [← hABc]
      exact subset_compl_iff_disjoint_right.2 h'
    have := compat_union_of_subset hC hA h.disjoint_CD h.disjoint_AC.symm h.disjoint_AD.symm
      (hT.compatible S hS C h.mem_C) (hT.compatible S hS D h.mem_D) hsub h2
    rwa [hCA] at this
  · have hsub : Sᶜ ⊆ A ∪ B := fun x hx =>
      (mem_union.1 (h' ▸ mem_univ x : x ∈ S ∪ (A ∪ B))).resolve_left (mem_compl.1 hx)
    have := compat_union_of_subset hA hC h.disjoint_AB h.disjoint_AC h.disjoint_BC
      (hT.compatible _ hSc A h.mem_A) (hT.compatible _ hSc B h.mem_B) hsub
      (fun e => h2 (by rw [← compl_compl S, e, hABc]))
    simpa only [compl_compl] using compat_compl_left this

/-! ### The far sides of an edge -/

/-- In a split family, a side `Q ⊆ C` such that `P ∪ Q` is a side is `C` itself, when `P` is
nonempty and disjoint from `C`, and a nonempty `D` is disjoint from both. -/
private theorem eq_of_subset_of_union_mem {T : Finset (Finset X)} (hT : IsSplitFamily T)
    {P C D Q : Finset X} (hC : C ∈ T) (hP : P.Nonempty) (hD : D.Nonempty) (hPC : Disjoint P C)
    (hPD : Disjoint P D) (hCD : Disjoint C D) (hQ : Q ∈ T) (hQC : Q ⊆ C) (hS : P ∪ Q ∈ T) :
    Q = C := by
  by_contra hne
  rcases hT.compatible _ hS C hC with h | h | h | h
  · obtain ⟨p, hp⟩ := hP
    exact disjoint_left.1 hPC hp (h (mem_union_left _ hp))
  · exact hne (Subset.antisymm hQC fun x hx =>
      (mem_union.1 (h hx)).resolve_left fun hxP => disjoint_left.1 hPC hxP hx)
  · obtain ⟨q, hq⟩ := hT.nonempty Q hQ
    exact disjoint_left.1 h (mem_union_right _ hq) (hQC hq)
  · obtain ⟨d, hd⟩ := hD
    rcases mem_union.1 (h ▸ mem_univ d : d ∈ P ∪ Q ∪ C) with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · exact disjoint_left.1 hPD h2 hd
      · exact disjoint_left.1 hCD (hQC h2) hd
    · exact disjoint_left.1 hCD h1 hd

/-- In a split family, if `P`, `C`, `D` partition the taxa (`C`, `D` sides), a side `Q` disjoint
from `P` such that `P ∪ Q` is a side is `C` or `D`. -/
private theorem eq_or_eq_of_union_mem {T : Finset (Finset X)} (hT : IsSplitFamily T)
    {P C D Q : Finset X} (hC : C ∈ T) (hD : D ∈ T) (hP : P.Nonempty) (hPC : Disjoint P C)
    (hPD : Disjoint P D) (hCD : Disjoint C D) (hcover : P ∪ C ∪ D = univ) (hQ : Q ∈ T)
    (hQP : Disjoint Q P) (hS : P ∪ Q ∈ T) : Q = C ∨ Q = D := by
  have hCne := hT.nonempty C hC
  have hDne := hT.nonempty D hD
  have hQCD : Q ⊆ C ∪ D := fun x hx => by
    rcases mem_union.1 (hcover ▸ mem_univ x : x ∈ P ∪ C ∪ D) with h | h
    · rcases mem_union.1 h with h' | h'
      · exact absurd h' (disjoint_left.1 hQP hx)
      · exact mem_union_left _ h'
    · exact mem_union_right _ h
  rcases hT.compatible Q hQ C hC with h | h | h | h
  · exact Or.inl (eq_of_subset_of_union_mem hT hC hP hDne hPC hPD hCD hQ h hS)
  · left
    rcases hT.compatible Q hQ D hD with h' | h' | h' | h'
    · obtain ⟨c, hc⟩ := hCne
      exact absurd (h' (h hc)) (disjoint_left.1 hCD hc)
    · exfalso
      have hU : P ∪ Q = univ := by
        rw [Subset.antisymm hQCD (union_subset h h'), ← union_assoc, hcover]
      obtain ⟨y, hy⟩ := hT.compl_nonempty _ hS
      rw [hU, compl_univ] at hy
      exact notMem_empty y hy
    · exact Subset.antisymm
        (fun x hx => (mem_union.1 (hQCD hx)).resolve_right (disjoint_left.1 h' hx)) h
    · exfalso
      obtain ⟨p, hp⟩ := hP
      rcases mem_union.1 (h' ▸ mem_univ p : p ∈ Q ∪ D) with h1 | h1
      · exact disjoint_left.1 hQP h1 hp
      · exact disjoint_left.1 hPD hp h1
  · right
    exact eq_of_subset_of_union_mem hT hD hP hCne hPD hPC hCD.symm hQ
      (fun x hx => (mem_union.1 (hQCD hx)).resolve_left (disjoint_left.1 h hx)) hS
  · exfalso
    obtain ⟨p, hp⟩ := hP
    rcases mem_union.1 (h ▸ mem_univ p : p ∈ Q ∪ C) with h1 | h1
    · exact disjoint_left.1 hQP h1 hp
    · exact disjoint_left.1 hPC hp h1

/-! ### A move keeps a tree binary -/

/-- **A nearest neighbor interchange keeps a tree binary.** -/
theorem IsBinaryTree.nni {T : Finset (Finset X)} (hT : IsBinaryTree T) {A B C D : Finset X}
    (h : IsNNIQuad T A B C D) : IsBinaryTree (Phylogenetics.nni T A B C D) := by
  have hU : IsUnrootedTree T := by
    obtain ⟨H, hH, hHT, -⟩ := hT
    exact ⟨H, hH, hHT⟩
  have hS := hU.isSplitFamily (hU.two_le_card_of_mem h.mem_A)
  -- in a binary tree, a side with at least two taxa is the disjoint union of two sides
  have hsplit : ∀ {S}, S ∈ T → 2 ≤ #S → ∃ P ∈ T, ∃ Q ∈ T, Disjoint P Q ∧ P ∪ Q = S := by
    obtain ⟨G, hG, rfl⟩ := isBinaryTree_iff.1 hT
    exact fun hS h2 => counts_unroot_split hG hS h2
  obtain ⟨r, -⟩ := hS.nonempty A h.mem_A
  have hA := hS.nonempty A h.mem_A
  have hB := hS.nonempty B h.mem_B
  have hC := hS.nonempty C h.mem_C
  have hD := hS.nonempty D h.mem_D
  have hABc : (A ∪ B)ᶜ = C ∪ D := h.compl_AB
  have hCDc : (C ∪ D)ᶜ = A ∪ B := by rw [← hABc, compl_compl]
  have hACc : (A ∪ C)ᶜ = B ∪ D := h.compl_AC
  have hBDc : (B ∪ D)ᶜ = A ∪ C := by rw [← hACc, compl_compl]
  have hACBD : Disjoint (A ∪ C) (B ∪ D) := by
    rw [← hACc]
    exact disjoint_compl_right
  have hold : ∀ {S}, S ∈ T → S ≠ A ∪ B → S ≠ C ∪ D → S ∈ Phylogenetics.nni T A B C D :=
    fun hS h1 h2 => mem_nni.2 (Or.inr (Or.inr ⟨hS, h1, h2⟩))
  have hAC' : A ∪ C ∈ Phylogenetics.nni T A B C D := mem_nni.2 (Or.inl rfl)
  have hBD' : B ∪ D ∈ Phylogenetics.nni T A B C D := mem_nni.2 (Or.inr (Or.inl rfl))
  have hA' := hold h.mem_A (ne_union_right hB h.disjoint_AB) (ne_union_left hC h.disjoint_AC)
  have hB' := hold h.mem_B (ne_union_left hA h.disjoint_AB.symm) (ne_union_left hC h.disjoint_BC)
  have hC' := hold h.mem_C (ne_union_left hA h.disjoint_AC.symm) (ne_union_right hD h.disjoint_CD)
  have hD' := hold h.mem_D (ne_union_left hA h.disjoint_AD.symm)
    (ne_union_left hC h.disjoint_CD.symm)
  refine isBinaryTree_of_exists_split ⟨?_, ?_, ?_, ?_, ?_⟩ r ?_
  · intro S hS'
    rcases mem_nni.1 hS' with rfl | rfl | ⟨hS', -, -⟩
    · exact hA.mono subset_union_left
    · exact hB.mono subset_union_left
    · exact hS.nonempty S hS'
  · intro S hS'
    rcases mem_nni.1 hS' with rfl | rfl | ⟨hS', -, -⟩
    · rw [hACc]
      exact hB.mono subset_union_left
    · rw [hBDc]
      exact hA.mono subset_union_left
    · exact hS.compl_nonempty S hS'
  · intro S hS'
    rcases mem_nni.1 hS' with rfl | rfl | ⟨hS', h1, h2⟩
    · rw [hACc]
      exact hBD'
    · rw [hBDc]
      exact hAC'
    · refine hold (hS.compl_mem S hS') (fun e => h2 ?_) (fun e => h1 ?_)
      · rw [← compl_compl S, e, hABc]
      · rw [← compl_compl S, e, hCDc]
  · intro x
    have hcard : ∀ {P Q : Finset X}, P.Nonempty → Q.Nonempty → Disjoint P Q → {x} ≠ P ∪ Q := by
      intro P Q hP hQ hPQ e
      have := congrArg card e
      rw [card_singleton, card_union_of_disjoint hPQ] at this
      have := hP.card_pos
      have := hQ.card_pos
      omega
    exact hold (hS.singleton_mem x) (hcard hA hB h.disjoint_AB) (hcard hC hD h.disjoint_CD)
  · intro S hS' S' hS''
    rcases mem_nni.1 hS' with rfl | rfl | ⟨hS', h1, h2⟩ <;>
      rcases mem_nni.1 hS'' with rfl | rfl | ⟨hS'', h1', h2'⟩
    · exact Or.inl Subset.rfl
    · exact Or.inr (Or.inr (Or.inl hACBD))
    · exact compatible_symm (h.compatible hS hS'' h1' h2')
    · exact Or.inr (Or.inr (Or.inl hACBD.symm))
    · exact Or.inl Subset.rfl
    · have := compat_compl_right (h.compatible hS hS'' h1' h2')
      rw [hACc] at this
      exact compatible_symm this
    · exact h.compatible hS hS' h1 h2
    · have := compat_compl_right (h.compatible hS hS' h1 h2)
      rwa [hACc] at this
    · exact hS.compatible S hS' S' hS''
  · intro S hS' h2S
    rcases mem_nni.1 hS' with rfl | rfl | ⟨hS', h1, h2⟩
    · exact ⟨A, hA', C, hC', h.disjoint_AC, rfl⟩
    · exact ⟨B, hB', D, hD', h.disjoint_BD, rfl⟩
    · obtain ⟨P, hP, Q, hQ, hPQ, rfl⟩ := hsplit hS' h2S
      have key : ∀ P Q, Q ∈ T → Disjoint P Q → (P = A ∪ B ∨ P = C ∪ D) → P ∪ Q ∈ T →
          ∃ P' ∈ Phylogenetics.nni T A B C D, ∃ Q' ∈ Phylogenetics.nni T A B C D,
            Disjoint P' Q' ∧ P' ∪ Q' = P ∪ Q := by
        intro P Q hQ hPQ hPe hPQT
        rcases hPe with rfl | rfl
        · rcases eq_or_eq_of_union_mem hS h.mem_C h.mem_D (hA.mono subset_union_left)
            (disjoint_union_left.2 ⟨h.disjoint_AC, h.disjoint_BC⟩)
            (disjoint_union_left.2 ⟨h.disjoint_AD, h.disjoint_BD⟩) h.disjoint_CD h.cover hQ
            hPQ.symm hPQT with e | e <;> rw [e]
          · exact ⟨A ∪ C, hAC', B, hB', disjoint_union_left.2 ⟨h.disjoint_AB, h.disjoint_BC.symm⟩,
              by ac_rfl⟩
          · exact ⟨B ∪ D, hBD', A, hA',
              disjoint_union_left.2 ⟨h.disjoint_AB.symm, h.disjoint_AD.symm⟩, by ac_rfl⟩
        · rcases eq_or_eq_of_union_mem hS h.mem_A h.mem_B (hC.mono subset_union_left)
            (disjoint_union_left.2 ⟨h.disjoint_AC.symm, h.disjoint_AD.symm⟩)
            (disjoint_union_left.2 ⟨h.disjoint_BC.symm, h.disjoint_BD.symm⟩) h.disjoint_AB
            (by rw [← h.cover]; ac_rfl) hQ hPQ.symm hPQT with e | e <;> rw [e]
          · exact ⟨A ∪ C, hAC', D, hD', disjoint_union_left.2 ⟨h.disjoint_AD, h.disjoint_CD⟩,
              by ac_rfl⟩
          · exact ⟨B ∪ D, hBD', C, hC',
              disjoint_union_left.2 ⟨h.disjoint_BC, h.disjoint_CD.symm⟩, by ac_rfl⟩
      by_cases hPe : P = A ∪ B ∨ P = C ∪ D
      · exact key P Q hQ hPQ hPe hS'
      by_cases hQe : Q = A ∪ B ∨ Q = C ∪ D
      · rw [union_comm]
        exact key Q P hP hPQ.symm hQe (union_comm P Q ▸ hS')
      rw [not_or] at hPe hQe
      exact ⟨P, hold hP hPe.1 hPe.2, Q, hold hQ hQe.1 hQe.2, hPQ, rfl⟩

/-- A tree one move away from a binary tree is binary. -/
theorem IsNNI.isBinaryTree {T T' : Finset (Finset X)} (hT : IsBinaryTree T) (h : IsNNI T T') :
    IsBinaryTree T' := by
  obtain ⟨A, B, C, D, hq, rfl⟩ := h
  exact hT.nni hq

/-- The trees one move away from a binary tree are binary. -/
theorem IsBinaryTree.of_mem_nniNeighbors {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (h : T' ∈ nniNeighbors T) : IsBinaryTree T' :=
  (mem_nniNeighbors.1 h).isBinaryTree hT

/-- The move changes the tree: the new split `A ∪ C | B ∪ D` is not a split of `T`. -/
theorem IsNNIQuad.nni_ne {T : Finset (Finset X)} (hT : IsBinaryTree T) {A B C D : Finset X}
    (h : IsNNIQuad T A B C D) : nni T A B C D ≠ T := by
  intro heq
  have hU : IsUnrootedTree T := by
    obtain ⟨H, hH, hHT, -⟩ := hT
    exact ⟨H, hH, hHT⟩
  have hAC : A ∪ C ∈ T := heq ▸ mem_nni.2 (Or.inl rfl)
  -- `A ∪ C` and `A ∪ B` meet in `A`, neither contains the other, and they miss `D`
  rcases hU.compatible hAC h.mem_AB with h' | h' | h' | h'
  · obtain ⟨c, hc⟩ := hU.nonempty_of_mem h.mem_C
    rcases mem_union.1 (h' (mem_union_right _ hc)) with h1 | h1
    · exact disjoint_left.1 h.disjoint_AC h1 hc
    · exact disjoint_left.1 h.disjoint_BC h1 hc
  · obtain ⟨b, hb⟩ := hU.nonempty_of_mem h.mem_B
    rcases mem_union.1 (h' (mem_union_right _ hb)) with h1 | h1
    · exact disjoint_left.1 h.disjoint_AB h1 hb
    · exact disjoint_left.1 h.disjoint_BC hb h1
  · obtain ⟨a, ha⟩ := hU.nonempty_of_mem h.mem_A
    exact disjoint_left.1 h' (mem_union_left _ ha) (mem_union_left _ ha)
  · obtain ⟨d, hd⟩ := hU.nonempty_of_mem h.mem_D
    rcases mem_union.1 (h' ▸ mem_univ d : d ∈ A ∪ C ∪ (A ∪ B)) with h1 | h1 <;>
      rcases mem_union.1 h1 with h2 | h2
    · exact disjoint_left.1 h.disjoint_AD h2 hd
    · exact disjoint_left.1 h.disjoint_CD h2 hd
    · exact disjoint_left.1 h.disjoint_AD h2 hd
    · exact disjoint_left.1 h.disjoint_BD h2 hd

end Phylogenetics
