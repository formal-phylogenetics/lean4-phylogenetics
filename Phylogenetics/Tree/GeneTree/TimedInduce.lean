module

public import Phylogenetics.Tree.GeneTree.Timed
public import Mathlib.Data.Finset.Preimage

/-!
# The timed tree induced on a set of taxa

`TimedTree.induce T g`: the timed tree that `T` induces on the taxa labelled by a partial
relabelling `g : X → Option Y`, relabelled by `g`. It is the rooted tree that `T` induces on these
taxa, in which the nodes left with one child are suppressed, as `Phylogenetics.GeneTree.restrict`
does for gene trees, and each of its nodes is at the height of the node of `T` with the same
labelled taxa below it: the most recent common ancestor of these taxa in `T`. It is `none` when `g`
labels no taxon of `T`. `TimedTree.induceAlong T e` is the tree induced along an embedding
`e : Y ↪ X`, through the partial inverse of `e`.

## Main results

* `TimedTree.Built.induce_spec`: for a built tree `T` and the partial inverse `g` of an embedding
  `e : Y ↪ X`, the induced tree is built; its taxa are the preimages of the taxa of `T`; its
  clusters are the nonempty preimages of the clusters of `T`; and the most recent common ancestor
  of a set `D` of its taxa is at the height of that of `e(D)` in `T`.
* `TimedTree.induce_join_joinOpt`, `TimedTree.leaves_induceAux`, `TimedTree.induceAux_some`: the
  tree induced by a join, its taxa, and the tree induced on all the taxa.
* `TimedTree.map_tree_induceAux`, `TimedTree.exists_height_induceAux`: the induced tree depends only
  on the tree of `T`, and each of its heights is the height of `T` at a cluster that depends only on
  the tree of `T`.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

namespace TimedTree

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The timed tree that the gene tree `t` with the heights `h` of its clusters induces on the
taxa labelled by `g`, relabelled by `g`; `none` if `g` labels none of its taxa. -/
def induceAux (g : X → Option Y) (h : Finset X → ℝ) : GeneTree X → Option (TimedTree Y)
  | .leaf x => (g x).map fun y => .leaf y (h {x})
  | .node l r =>
    match induceAux g h l, induceAux g h r with
    | some l', some r' => some (l'.join r' (h (l.leafSet ∪ r.leafSet)))
    | some l', none => some l'
    | none, r' => r'

/-- The timed tree that `T` induces on the taxa labelled by the partial relabelling `g`,
relabelled by `g`: the rooted tree induced on these taxa, with the nodes left with one child
suppressed, each node at the height of the most recent common ancestor in `T` of the taxa below
it; `none` if `g` labels none of the taxa of `T`. -/
def induce (T : TimedTree X) (g : X → Option Y) : Option (TimedTree Y) :=
  induceAux g T.height T.tree

/-- Two optional lineages joined at height `t`: their join when both exist, the one that exists
otherwise. -/
def joinOpt : Option (TimedTree Y) → Option (TimedTree Y) → ℝ → Option (TimedTree Y)
  | some a, some b, t => some (a.join b t)
  | some a, none, _ => some a
  | none, b, _ => b

/-! ### The induced tree -/

/-- `induceAux` reads the heights only on the clusters of the tree. -/
theorem induceAux_congr (g : X → Option Y) {h h' : Finset X → ℝ} :
    ∀ (t : GeneTree X), (∀ C ∈ t.clusters, h C = h' C) → induceAux g h t = induceAux g h' t
  | .leaf x, hh => by
    simp only [induceAux, hh {x} (by simp [GeneTree.clusters])]
  | .node l r, hh => by
    have hl := induceAux_congr g l fun C hC =>
      hh C (by rw [GeneTree.clusters]; exact mem_insert_of_mem (mem_union_left _ hC))
    have hr := induceAux_congr g r fun C hC =>
      hh C (by rw [GeneTree.clusters]; exact mem_insert_of_mem (mem_union_right _ hC))
    have hroot := hh (l.leafSet ∪ r.leafSet) (by rw [GeneTree.clusters]; exact mem_insert_self _ _)
    simp only [induceAux, hl, hr, hroot]

theorem induce_leaf (g : X → Option Y) (x : X) (h : ℝ) :
    (leaf x h).induce g = (g x).map fun y => leaf y h := rfl

/-- The tree induced by a join. -/
theorem induce_join (g : X → Option Y) {u v : TimedTree X}
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) (t : ℝ) :
    (u.join v t).induce g =
      match u.induce g, v.induce g with
      | some l', some r' => some (l'.join r' t)
      | some l', none => some l'
      | none, r' => r' := by
  have hu : induceAux g (u.join v t).height u.tree = u.induce g :=
    induceAux_congr g u.tree fun C hC => height_join_of_mem_left t hd hC
  have hv : induceAux g (u.join v t).height v.tree = v.induce g :=
    induceAux_congr g v.tree fun C hC => height_join_of_mem_right t hd hC
  simp only [induce, tree_join, induceAux, hu, hv, height_join_union]

/-- The timed tree induced by a node: the join of the trees induced by its children. -/
theorem induceAux_node (g : X → Option Y) (h : Finset X → ℝ) (l r : GeneTree X) :
    induceAux g h (.node l r) =
      joinOpt (induceAux g h l) (induceAux g h r) (h (l.leafSet ∪ r.leafSet)) := by
  simp only [induceAux]
  cases induceAux g h l <;> cases induceAux g h r <;> rfl

/-- The timed tree induced by a join of lineages with disjoint taxa. -/
theorem induce_join_joinOpt {u v : TimedTree X} (hd : Disjoint u.tree.leafSet v.tree.leafSet)
    (g : X → Option Y) (t : ℝ) :
    (u.join v t).induce g = joinOpt (u.induce g) (v.induce g) t := by
  unfold induce
  rw [tree_join, induceAux_node, height_join_union t,
    induceAux_congr g u.tree (h' := u.height) fun C hC => height_join_of_mem_left t hd hC,
    induceAux_congr g v.tree (h' := v.height) fun C hC => height_join_of_mem_right t hd hC]

/-- The taxa of an induced timed tree are the labels of the labelled taxa. -/
theorem leaves_induceAux (g : X → Option Y) (h : Finset X → ℝ) :
    ∀ t : GeneTree X,
      ((induceAux g h t).elim [] fun T => T.tree.leaves) = t.leaves.filterMap g
  | .leaf x => by
    simp only [induceAux, GeneTree.leaves, List.filterMap_cons, List.filterMap_nil]
    cases g x <;> rfl
  | .node l r => by
    have hl := leaves_induceAux g h l
    have hr := leaves_induceAux g h r
    rw [induceAux_node, GeneTree.leaves, List.filterMap_append, ← hl, ← hr]
    rcases induceAux g h l with _ | a <;> rcases induceAux g h r with _ | b <;>
      simp [joinOpt, TimedTree.join, GeneTree.leaves]

/-- The tree of an induced timed tree does not depend on the heights. -/
theorem map_tree_induceAux (g : X → Option Y) (h h' : Finset X → ℝ) :
    ∀ t : GeneTree X, (induceAux g h t).map TimedTree.tree = (induceAux g h' t).map TimedTree.tree
  | .leaf x => by
    simp only [induceAux]
    cases g x <;> rfl
  | .node l r => by
    have hl := map_tree_induceAux g h h' l
    have hr := map_tree_induceAux g h h' r
    rw [induceAux_node, induceAux_node]
    rcases el : induceAux g h l with _ | a <;> rcases el' : induceAux g h' l with _ | a' <;>
      rcases er : induceAux g h r with _ | b <;> rcases er' : induceAux g h' r with _ | b' <;>
      rw [el, el'] at hl <;> rw [er, er'] at hr <;> simp_all [joinOpt]

/-- The heights of an induced timed tree are heights of the original tree at clusters that
depend only on its tree. -/
theorem exists_height_induceAux (g : X → Option Y) :
    ∀ t : GeneTree X, ∃ sel : Finset Y → Finset X, ∀ (h : Finset X → ℝ) (T' : TimedTree Y),
      induceAux g h t = some T' → ∀ D, T'.height D = h (sel D)
  | .leaf x => by
    refine ⟨fun _ => {x}, fun h T' hT' D => ?_⟩
    simp only [induceAux, Option.map_eq_some_iff] at hT'
    obtain ⟨y, -, rfl⟩ := hT'
    rfl
  | .node l r => by
    obtain ⟨sl, hsl⟩ := exists_height_induceAux g l
    obtain ⟨sr, hsr⟩ := exists_height_induceAux g r
    let itl := (induceAux g 0 l).map TimedTree.tree
    let itr := (induceAux g 0 r).map TimedTree.tree
    refine ⟨fun D => match itl, itr with
      | some tl, some tr => if D = tl.leafSet ∪ tr.leafSet then l.leafSet ∪ r.leafSet
          else if D ∈ tl.clusters then sl D else sr D
      | some _, none => sl D
      | none, _ => sr D, fun h T' hT' D => ?_⟩
    have hl := map_tree_induceAux g h 0 l
    have hr := map_tree_induceAux g h 0 r
    rw [induceAux_node] at hT'
    rcases el : induceAux g h l with _ | a <;> rcases er : induceAux g h r with _ | b <;>
      rw [el] at hT' hl <;> rw [er] at hT' hr <;> simp only [joinOpt] at hT'
    · exact absurd hT' (by simp)
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = none := by simpa [itl] using hl.symm
      simp only [hitl]
      exact hsr h _ er D
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = some a.tree := by simpa [itl] using hl.symm
      have hitr : itr = none := by simpa [itr] using hr.symm
      simp only [hitl, hitr]
      exact hsl h _ el D
    · obtain rfl := Option.some_injective _ hT'
      have hitl : itl = some a.tree := by simpa [itl] using hl.symm
      have hitr : itr = some b.tree := by simpa [itr] using hr.symm
      simp only [hitl, hitr]
      rw [TimedTree.height_join]
      split_ifs
      · rfl
      · exact hsl h _ el D
      · exact hsr h _ er D

/-- Inducing on all the taxa keeps the tree and the heights of its clusters. -/
theorem induceAux_some (h : Finset Y → ℝ) :
    ∀ t : GeneTree Y, ∃ T', induceAux some h t = some T' ∧ T'.tree = t ∧
      ∀ C ∈ t.clusters, T'.height C = h C
  | .leaf x => ⟨.leaf x (h {x}), rfl, rfl, fun C hC => by
      simp only [GeneTree.clusters, Finset.mem_singleton] at hC
      subst hC
      rfl⟩
  | .node l r => by
    obtain ⟨l', hl, hlt, hlh⟩ := induceAux_some h l
    obtain ⟨r', hr, hrt, hrh⟩ := induceAux_some h r
    refine ⟨l'.join r' (h (l.leafSet ∪ r.leafSet)), ?_, by simp [hlt, hrt], fun C hC => ?_⟩
    · rw [induceAux_node, hl, hr]
      rfl
    · rw [height_join, hlt, hrt]
      simp only [GeneTree.clusters, Finset.mem_insert, Finset.mem_union] at hC
      split_ifs with h1 h2
      · rw [h1]
      · exact hlh C h2
      · rcases hC with hC | hC | hC
        · exact absurd hC h1
        · exact absurd hC h2
        · exact hrh C hC

/-- Inducing a tree with lowered heights is lowering the induced tree. -/
theorem induceAux_lower (g : X → Option Y) (h : Finset X → ℝ) (c : ℝ) :
    ∀ t : GeneTree X, induceAux g (fun C => h C - c) t = (induceAux g h t).map (·.lower c)
  | .leaf x => by
    simp only [induceAux, Option.map_map]
    rfl
  | .node l r => by
    rw [induceAux_node, induceAux_node, induceAux_lower g h c l, induceAux_lower g h c r]
    rcases induceAux g h l with _ | a <;> rcases induceAux g h r with _ | b <;>
      simp [joinOpt, lower_join]

/-- The tree induced by a tree with lowered heights is the induced tree with lowered heights. -/
theorem induce_lower (T : TimedTree X) (c : ℝ) (g : X → Option Y) :
    (T.lower c).induce g = (T.induce g).map (·.lower c) :=
  induceAux_lower g T.height c T.tree

/-- The timed tree that `T` induces along the embedding `e : Y ↪ X`: the tree that it induces on
the taxa `e y`, relabelled `y` (a leaf if `T` has none of them). -/
def induceAlong [Nonempty Y] (T : TimedTree X) (e : Y ↪ X) : TimedTree Y :=
  (T.induce (Function.partialInv e)).getD (.leaf (Classical.arbitrary Y) 0)

/-- **The timed tree induced by a built tree.** Let `g` be the partial relabelling inverse to the
embedding `e`. The tree that a built tree `T` induces on the taxa labelled by `g` is `none` exactly
when no taxon of `T` is labelled; otherwise it is built, its taxa are the labels of the taxa of
`T`, its clusters are the nonempty sets of labels of the clusters of `T`, its root is no higher
than that of `T`, and the most recent common ancestor of a set `D` of its taxa is at the height of
the most recent common ancestor of `e(D)` in `T`. -/
theorem Built.induce_spec {e : Y ↪ X} {g : X → Option Y}
    (hg : ∀ x y, g x = some y ↔ e y = x) {T : TimedTree X} (hT : T.Built) :
    (T.induce g = none ↔ Finset.preimage T.tree.leafSet e e.injective.injOn = ∅) ∧
      ∀ R, T.induce g = some R → R.Built ∧
        R.tree.leafSet = Finset.preimage T.tree.leafSet e e.injective.injOn ∧
        (∀ D, D ∈ R.tree.clusters ↔
          D.Nonempty ∧ ∃ C ∈ T.tree.clusters, Finset.preimage C e e.injective.injOn = D) ∧
        R.rootHeight ≤ T.rootHeight ∧
        ∀ D : Finset Y, D.Nonempty → D ⊆ R.tree.leafSet →
          R.mrcaHeight D = T.mrcaHeight (D.map e) := by
  induction hT with
  | leaf x h =>
    have hpre : ∀ y, g x = some y → Finset.preimage {x} e e.injective.injOn = {y} := by
      intro y hy
      ext y'
      rw [Finset.mem_preimage, mem_singleton, mem_singleton, ← (hg x y).1 hy]
      exact e.injective.eq_iff
    rcases hgx : g x with _ | y
    · refine ⟨?_, fun R hR => ?_⟩
      · simp only [induce_leaf, hgx, Option.map_none, true_iff, tree_leaf,
          GeneTree.leafSet_leaf]
        refine eq_empty_of_forall_notMem fun y hy => ?_
        rw [Finset.mem_preimage, mem_singleton] at hy
        rw [(hg x y).2 hy] at hgx
        simp at hgx
      · simp [induce_leaf, hgx] at hR
    · refine ⟨?_, fun R hR => ?_⟩
      · simp only [induce_leaf, hgx, Option.map_some, reduceCtorEq, false_iff, tree_leaf,
          GeneTree.leafSet_leaf, hpre y hgx]
        exact (singleton_nonempty y).ne_empty
      · simp only [induce_leaf, hgx, Option.map_some, Option.some.injEq] at hR
        subst hR
        simp only [tree_leaf, GeneTree.leafSet_leaf, hpre y hgx, rootHeight_leaf, le_refl, true_and]
        refine ⟨.leaf y h, ?_, fun D hD hDy => ?_⟩
        · intro D
          simp only [GeneTree.clusters, mem_singleton, exists_eq_left, hpre y hgx]
          constructor
          · rintro rfl
            exact ⟨singleton_nonempty y, rfl⟩
          · exact fun h => h.2.symm
        · have hDy' : D = {y} := Subset.antisymm hDy (singleton_subset_iff.2 (by
            obtain ⟨z, hz⟩ := hD
            rw [mem_singleton.1 (hDy hz)] at hz
            exact hz))
          subst hDy'
          rw [map_singleton, (hg x y).1 hgx]
          have h1 : (TimedTree.leaf y h).mrcaHeight {y} = h :=
            mrcaHeight_eq_of ⟨{y}, mem_singleton_self _, Subset.rfl, rfl⟩ fun C _ _ => le_rfl
          have h2 : (TimedTree.leaf x h).mrcaHeight {x} = h :=
            mrcaHeight_eq_of ⟨{x}, mem_singleton_self _, Subset.rfl, rfl⟩ fun C _ _ => le_rfl
          rw [h1, h2]
  | @join u v t hu hv hd hut hvt ihu ihv =>
    have hpre : Finset.preimage (u.join v t).tree.leafSet e e.injective.injOn =
        Finset.preimage u.tree.leafSet e e.injective.injOn ∪
          Finset.preimage v.tree.leafSet e e.injective.injOn := by
      rw [leafSet_join, Finset.preimage_union]
    have hdpre : Disjoint (Finset.preimage u.tree.leafSet e e.injective.injOn)
        (Finset.preimage v.tree.leafSet e e.injective.injOn) :=
      disjoint_left.2 fun y hyu hyv =>
        disjoint_left.1 hd (Finset.mem_preimage.1 hyu) (Finset.mem_preimage.1 hyv)
    -- a cluster of a side with no labelled taxon has no labelled taxon
    have hempty : ∀ w : TimedTree X, Finset.preimage w.tree.leafSet e e.injective.injOn = ∅ →
        ∀ C ∈ w.tree.clusters, Finset.preimage C e e.injective.injOn = ∅ := fun w hw C hC =>
      subset_empty.1 (hw ▸ Finset.monotone_preimage e.injective
        (GeneTree.subset_leafSet_of_mem_clusters hC))
    -- the most recent common ancestors of `T` on one side
    have hmL : ∀ D : Finset Y, D.Nonempty → D ⊆ Finset.preimage u.tree.leafSet e e.injective.injOn →
        (u.join v t).mrcaHeight (D.map e) = u.mrcaHeight (D.map e) := by
      intro D hD hDu
      have hS := Finset.map_subset_iff_subset_preimage.2 hDu
      rw [mrcaHeight_join_left t hd hS (hD.map), min_eq_right
        ((mrcaHeight_le_rootHeight hS).trans hut)]
    have hmR : ∀ D : Finset Y, D.Nonempty → D ⊆ Finset.preimage v.tree.leafSet e e.injective.injOn →
        (u.join v t).mrcaHeight (D.map e) = v.mrcaHeight (D.map e) := by
      intro D hD hDv
      have hS := Finset.map_subset_iff_subset_preimage.2 hDv
      rw [mrcaHeight_join_right t hd hS (hD.map), min_eq_right
        ((mrcaHeight_le_rootHeight hS).trans hvt)]
    obtain ⟨hun, hus⟩ := ihu
    obtain ⟨hvn, hvs⟩ := ihv
    rw [induce_join g hd t]
    rcases hu' : u.induce g with _ | Ru <;> rcases hv' : v.induce g with _ | Rv
    · -- no labelled taxon
      simp only [hpre, hun.1 hu', hvn.1 hv', union_empty, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, and_true]
    · -- labelled taxa on the right only
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hvs Rv hv'
      have hu0 := hun.1 hu'
      have hv0 : Finset.preimage v.tree.leafSet e e.injective.injOn ≠ ∅ := fun h => by
        rw [hvn.2 h] at hv'
        exact absurd hv' (by simp)
      simp only [hpre, hu0, empty_union, reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨hv0, fun R hR => ?_⟩
      subst hR
      refine ⟨hRb, hRl, fun D => ?_, hRt.trans (by rw [rootHeight_join]; exact hvt),
        fun D hD hDR => ?_⟩
      · rw [hRc D, clusters_join]
        simp only [mem_insert, mem_union]
        constructor
        · rintro ⟨hD, C, hC, rfl⟩
          exact ⟨hD, C, Or.inr (Or.inr hC), rfl⟩
        · rintro ⟨hD, C, hC | hC | hC, rfl⟩
          · subst hC
            have h' : Finset.preimage (u.tree.leafSet ∪ v.tree.leafSet) e e.injective.injOn =
                Finset.preimage v.tree.leafSet e e.injective.injOn := by
              rw [Finset.preimage_union, hu0, empty_union]
            rw [h'] at hD ⊢
            exact ⟨hD, v.tree.leafSet, v.tree.leafSet_mem_clusters, rfl⟩
          · rw [hempty u hu0 C hC] at hD
            exact absurd hD not_nonempty_empty
          · exact ⟨hD, C, hC, rfl⟩
      · rw [hRm D hD hDR, hmR D hD (hRl ▸ hDR)]
    · -- labelled taxa on the left only
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hus Ru hu'
      have hv0 := hvn.1 hv'
      have hu0 : Finset.preimage u.tree.leafSet e e.injective.injOn ≠ ∅ := fun h => by
        rw [hun.2 h] at hu'
        exact absurd hu' (by simp)
      simp only [hpre, hv0, union_empty, reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨hu0, fun R hR => ?_⟩
      subst hR
      refine ⟨hRb, hRl, fun D => ?_, hRt.trans (by rw [rootHeight_join]; exact hut),
        fun D hD hDR => ?_⟩
      · rw [hRc D, clusters_join]
        simp only [mem_insert, mem_union]
        constructor
        · rintro ⟨hD, C, hC, rfl⟩
          exact ⟨hD, C, Or.inr (Or.inl hC), rfl⟩
        · rintro ⟨hD, C, hC | hC | hC, rfl⟩
          · subst hC
            have h' : Finset.preimage (u.tree.leafSet ∪ v.tree.leafSet) e e.injective.injOn =
                Finset.preimage u.tree.leafSet e e.injective.injOn := by
              rw [Finset.preimage_union, hv0, union_empty]
            rw [h'] at hD ⊢
            exact ⟨hD, u.tree.leafSet, u.tree.leafSet_mem_clusters, rfl⟩
          · exact ⟨hD, C, hC, rfl⟩
          · rw [hempty v hv0 C hC] at hD
            exact absurd hD not_nonempty_empty
      · rw [hRm D hD hDR, hmL D hD (hRl ▸ hDR)]
    · -- labelled taxa on both sides
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hus Ru hu'
      obtain ⟨hSb, hSl, hSc, hSt, hSm⟩ := hvs Rv hv'
      have hu0 : Finset.preimage u.tree.leafSet e e.injective.injOn ≠ ∅ := fun h => by
        rw [hun.2 h] at hu'
        exact absurd hu' (by simp)
      have hdR : Disjoint Ru.tree.leafSet Rv.tree.leafSet := hRl ▸ hSl ▸ hdpre
      simp only [reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨fun h => hu0 (subset_empty.1 (h ▸ hpre ▸ subset_union_left)), fun R hR => ?_⟩
      subst hR
      refine ⟨.join hRb hSb hdR (hRt.trans hut) (hSt.trans hvt), by rw [leafSet_join, hRl, hSl,
        hpre], fun D => ?_, by rw [rootHeight_join, rootHeight_join], fun D hD hDR => ?_⟩
      · rw [clusters_join, clusters_join, mem_insert, mem_union, hRc, hSc, hRl, hSl]
        simp only [mem_insert, mem_union]
        constructor
        · rintro (rfl | ⟨hD, C, hC, rfl⟩ | ⟨hD, C, hC, rfl⟩)
          · refine ⟨?_, _, Or.inl rfl, Finset.preimage_union _⟩
            obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hu0
            exact ⟨y, mem_union_left _ hy⟩
          · exact ⟨hD, C, Or.inr (Or.inl hC), rfl⟩
          · exact ⟨hD, C, Or.inr (Or.inr hC), rfl⟩
        · rintro ⟨hD, C, rfl | hC | hC, rfl⟩
          · exact Or.inl (Finset.preimage_union _)
          · exact Or.inr (Or.inl ⟨hD, C, hC, rfl⟩)
          · exact Or.inr (Or.inr ⟨hD, C, hC, rfl⟩)
      · rw [leafSet_join] at hDR
        by_cases hDu : D ⊆ Ru.tree.leafSet
        · rw [mrcaHeight_join_left t hdR hDu hD, hRm D hD hDu,
            mrcaHeight_join_left t hd (Finset.map_subset_iff_subset_preimage.2 (hRl ▸ hDu))
              hD.map]
        · by_cases hDv : D ⊆ Rv.tree.leafSet
          · rw [mrcaHeight_join_right t hdR hDv hD, hSm D hD hDv,
              mrcaHeight_join_right t hd (Finset.map_subset_iff_subset_preimage.2 (hSl ▸ hDv))
                hD.map]
          · rw [mrcaHeight_join_of_not_subset t hDR hDu hDv,
              mrcaHeight_join_of_not_subset t
                (by rw [Finset.map_subset_iff_subset_preimage, Finset.preimage_union, ← hRl, ← hSl]
                    exact hDR)
                (by rw [Finset.map_subset_iff_subset_preimage, ← hRl]; exact hDu)
                (by rw [Finset.map_subset_iff_subset_preimage, ← hSl]; exact hDv)]

end TimedTree

end Phylogenetics
