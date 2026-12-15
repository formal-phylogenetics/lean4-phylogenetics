module

public import Phylogenetics.Tree.GeneTree.Timed

/-!
# Kingman's coalescent with coalescence times in one population

Kingman's coalescent run on a list of lineages, timed trees (`Phylogenetics.TimedTree`), present in
one population: while `n ≥ 2` lineages are present, the next coalescence comes after a waiting
time, a pair of the lineages merges into one lineage at that height, and the process stops at the
top of the population (`⊤` for a population that lasts forever). Under Kingman's coalescent the
waiting time with `n` lineages is exponential with rate `C(n, 2)` (`coalescenceRate`) and the pair
is uniform among the `C(n, 2)` pairs, independent of the waiting time; here the waiting times
`wait n` and the indices `pick n` of the pairs are arbitrary, and their laws are given in
`Phylogenetics.Coalescent.Times.Sources`.

[J. F. C. Kingman, *The coalescent*, Stochastic Process. Appl. 13 (1982) 235–248]

* `lineagePairs n`: the `C(n, 2)` pairs of positions `i < j < n`; `pairAt n q`: the pair number `q`.
* `mergeLineages ls i j t`: the lineages after those at positions `i < j` coalesce at height `t`.
* `coalesceIn wait pick top steps t ls`, `coalescePopulation wait pick top t ls`: the coalescent in
  one population, entered by the lineages `ls` at height `t`.
* `mergeTrees`, `runMerges`, `numMerges`: the same without the heights, on the gene trees of the
  lineages.
* `lineageTaxa ls`: the taxa of the lineages; `BuiltLineagesAt P ls t`: built lineages
  (`TimedTree.Built`) with roots no higher than `t`, satisfying `P`, with distinct taxa.

## Main results

* `map_tree_coalesceIn`: the gene trees of the lineages leaving the population are obtained by
  `numMerges` coalescences of the gene trees of the lineages entering it, the pairs chosen by
  `pick`; `numMerges_top`: above the root all the lineages coalesce.
* `coalesceIn_builtLineagesAt`, `lineageTaxa_coalesceIn_perm`: with nonnegative waiting times, the
  coalescent keeps the lineages built, at heights growing towards the root, with the same taxa.
* `coalesceIn_congr`: the coalescent reads the waiting times and the pairs only for at most as many
  lineages as enter the population.
-/

@[expose] public noncomputable section

open Finset

namespace Phylogenetics

/-- The rate `C(n, 2)` at which `n` lineages coalesce in a population (Kingman 1982). -/
def coalescenceRate (n : ℕ) : ℝ := (n.choose 2 : ℕ)

theorem coalescenceRate_pos (k : ℕ) : 0 < coalescenceRate (k + 2) := by
  unfold coalescenceRate
  exact_mod_cast Nat.choose_pos (by omega)

/-- Among `k + 2` lineages there is at least one pair. -/
instance (k : ℕ) : NeZero ((k + 2).choose 2) := ⟨(Nat.choose_pos (by omega)).ne'⟩

/-! ### Kingman's coalescent in one population -/

section Population

variable {X : Type*} [DecidableEq X]

/-- The pairs of positions `(i, j)`, `i < j < n`, among `n` lineages: the `C(n, 2)` pairs that can
coalesce. -/
def lineagePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

/-- The positions of the pair number `q` among `n` lineages (`(0, 1)` when there is no such
pair). -/
def pairAt (n q : ℕ) : ℕ × ℕ := (lineagePairs n).getD q (0, 1)

/-- The lineages after the lineages at positions `i < j` of `ls` coalesce at height `t`: the two
are removed and the joined lineage is put last. -/
def mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) : List (TimedTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [u.join v t]
  | _, _ => ls

/-- **Kingman's coalescent in one population**, for at most `steps` coalescences. The lineages
`ls` are present at height `t`. With `n ≥ 2` lineages, the next coalescence comes after the
waiting time `wait n` (an exponential time of rate `C(n, 2)` under Kingman's coalescent); if it
comes before the top `top` of the population, the pair number `pick n` of `lineagePairs n` (a
uniform pair under Kingman's coalescent) coalesces and the process continues from the new height;
otherwise the lineages leave the population unchanged. -/
def coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ℕ → ℝ → List (TimedTree X) → List (TimedTree X)
  | 0, _, ls => ls
  | steps + 1, t, ls =>
    if 2 ≤ ls.length ∧ ((t + wait ls.length : ℝ) : WithTop ℝ) < top then
      let p := pairAt ls.length (pick ls.length)
      coalesceIn wait pick top steps (t + wait ls.length)
        (mergeLineages ls p.1 p.2 (t + wait ls.length))
    else ls

/-- Kingman's coalescent in one population, entered by the lineages `ls` at height `t`, up to the
top `top` of the population: `coalesceIn` with enough steps for all the lineages to coalesce. -/
def coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TimedTree X)) : List (TimedTree X) :=
  coalesceIn wait pick top ls.length t ls

end Population

/-! ### The topology of the lineages: coalescences without heights -/

section Topology

variable {X : Type*}

/-- The trees after the trees at positions `i < j` of `ls` are joined: the two are removed and the
joined tree is put last (`mergeLineages` without the heights). -/
def mergeTrees (ls : List (GeneTree X)) (i j : ℕ) : List (GeneTree X) :=
  match ls[i]?, ls[j]? with
  | some u, some v => (ls.eraseIdx j).eraseIdx i ++ [.node u v]
  | _, _ => ls

/-- The positions of the pair of lineages that coalesces among `n` lineages for the choice
`pick n`. -/
def pairOf (pick : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := pairAt n (pick n)

/-- `m` successive coalescences, the pairs chosen by `pick`: the topology of `coalesceIn`. -/
def runMerges (pick : ℕ → ℕ) : ℕ → List (GeneTree X) → List (GeneTree X)
  | 0, ls => ls
  | m + 1, ls =>
    runMerges pick m (mergeTrees ls (pairOf pick ls.length).1 (pairOf pick ls.length).2)

/-- The number of coalescences that `coalesceIn wait pick top steps t` performs on `n`
lineages. -/
def numMerges (wait : ℕ → ℝ) (top : WithTop ℝ) : ℕ → ℝ → ℕ → ℕ
  | 0, _, _ => 0
  | s + 1, t, n =>
    if 2 ≤ n ∧ ((t + wait n : ℝ) : WithTop ℝ) < top then
      numMerges wait top s (t + wait n) (n - 1) + 1
    else 0

/-- The pairs of `lineagePairs n` are pairs of positions `i < j < n`. -/
theorem mem_lineagePairs {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ lineagePairs n) : p.1 < p.2 ∧ p.2 < n := by
  unfold lineagePairs at hp
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨j, hj, i, hi, rfl⟩ := hp
  exact ⟨hi, hj⟩

/-- The pairs of `lineagePairs n` are the pairs of positions `i < j < n`. From lean4-caster
(`Caster/Hudson/AtomRoot.lean`, `mem_lineagePairs_iff`),
<https://github.com/formal-phylogenetics>. -/
theorem mem_lineagePairs_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ lineagePairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  constructor
  · exact mem_lineagePairs
  · rintro ⟨h1, h2⟩
    simp only [lineagePairs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨p.2, h2, p.1, h1, rfl⟩

/-- Among `n ≥ 2` lineages, `pairOf` gives two positions `i < j < n`. -/
theorem pairOf_lt (pick : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (pairOf pick n).1 < (pairOf pick n).2 ∧ (pairOf pick n).2 < n := by
  unfold pairOf pairAt
  rw [List.getD_eq_getElem?_getD]
  rcases h : (lineagePairs n)[pick n]? with _ | p
  · simp only [Option.getD_none]
    omega
  · exact mem_lineagePairs (List.mem_of_getElem? h)

/-- Merging two trees does not lengthen the list. -/
theorem length_mergeTrees_le (ls : List (GeneTree X)) (i j : ℕ) :
    (mergeTrees ls i j).length ≤ ls.length := by
  unfold mergeTrees
  rcases hi : ls[i]? with _ | u <;> rcases hj : ls[j]? with _ | v <;> simp only [le_refl]
  have hj' : j < ls.length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [List.length_append, List.length_singleton, List.length_eraseIdx]
  split_ifs <;> omega

/-- Merging the trees at positions `i < j` shortens the list by one. -/
theorem length_mergeTrees {ls : List (GeneTree X)} {i j : ℕ} (hij : i < j) (hj : j < ls.length) :
    (mergeTrees ls i j).length = ls.length - 1 := by
  unfold mergeTrees
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]
  simp only
  rw [List.length_append, List.length_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hj]; omega),
    List.length_eraseIdx_of_lt hj, List.length_singleton]
  omega

/-- After `m < n` coalescences among `n` lineages, `n - m` lineages are left. -/
theorem length_runMerges (pick : ℕ → ℕ) {m : ℕ} {ls : List (GeneTree X)} (hm : m < ls.length) :
    (runMerges pick m ls).length = ls.length - m := by
  induction m generalizing ls with
  | zero => rfl
  | succ m ih =>
    have h := pairOf_lt pick (n := ls.length) (by omega)
    rw [runMerges, ih (by rw [length_mergeTrees h.1 h.2]; omega), length_mergeTrees h.1 h.2]
    omega

/-- `runMerges` only reads the choices of pairs for at most as many lineages as it starts with. -/
theorem runMerges_congr {pick pick' : ℕ → ℕ} (m : ℕ) {ls : List (GeneTree X)}
    (h : ∀ n ≤ ls.length, pick n = pick' n) : runMerges pick m ls = runMerges pick' m ls := by
  induction m generalizing ls with
  | zero => rfl
  | succ m ih =>
    rw [runMerges, runMerges, pairOf, pairOf, h _ le_rfl]
    exact ih fun n hn => h n (hn.trans (length_mergeTrees_le _ _ _))

variable [DecidableEq X]

/-- The trees of the lineages after a coalescence are the merged trees. -/
theorem map_tree_mergeLineages (ls : List (TimedTree X)) (i j : ℕ) (t : ℝ) :
    (mergeLineages ls i j t).map TimedTree.tree = mergeTrees (ls.map TimedTree.tree) i j := by
  unfold mergeLineages mergeTrees
  rw [List.getElem?_map, List.getElem?_map]
  rcases ls[i]? with _ | u <;> rcases ls[j]? with _ | v <;>
    simp [List.eraseIdx_map, TimedTree.join]

/-- The trees of the lineages after Kingman's coalescent in one population: `numMerges`
coalescences of the trees, the pairs chosen by `pick`. -/
theorem map_tree_coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (steps : ℕ) (t : ℝ)
    (ls : List (TimedTree X)) :
    (coalesceIn wait pick top steps t ls).map TimedTree.tree =
      runMerges pick (numMerges wait top steps t ls.length) (ls.map TimedTree.tree) := by
  induction steps generalizing t ls with
  | zero => rfl
  | succ s ih =>
    rw [coalesceIn, numMerges]
    split_ifs with h
    · have hp := pairOf_lt pick h.1
      have hlen : (mergeLineages ls (pairOf pick ls.length).1 (pairOf pick ls.length).2
          (t + wait ls.length)).length = ls.length - 1 := by
        rw [← List.length_map (f := TimedTree.tree), map_tree_mergeLineages,
          length_mergeTrees hp.1 (by simpa using hp.2), List.length_map]
      simp only [runMerges]
      rw [← pairOf, ih, hlen, map_tree_mergeLineages, List.length_map]
    · rfl

/-- In the population above the root, all the lineages coalesce. -/
theorem numMerges_top (wait : ℕ → ℝ) (s : ℕ) (t : ℝ) {n : ℕ} (hn : n - 1 ≤ s) :
    numMerges wait ⊤ s t n = n - 1 := by
  induction s generalizing t n with
  | zero => rw [numMerges]; omega
  | succ s ih =>
    rw [numMerges]
    split_ifs with h
    · rw [ih _ (by omega)]
      omega
    · simp only [WithTop.coe_lt_top, and_true, not_le] at h
      omega

/-- Kingman's coalescent in one population with two lineages entering at `t`: they coalesce
when the waiting time ends before the top. -/
theorem numMerges_two (wait : ℕ → ℝ) (top : WithTop ℝ) (t : ℝ) :
    numMerges wait top 2 t 2 = if ((t + wait 2 : ℝ) : WithTop ℝ) < top then 1 else 0 := by
  rw [numMerges, numMerges]
  by_cases h : ((t + wait 2 : ℝ) : WithTop ℝ) < top
  · rw [ite_eq_left ⟨le_rfl, h⟩, ite_eq_left h, ite_eq_right (fun h' => absurd h'.1 (by norm_num))]
  · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]

/-- Kingman's coalescent in one population with three lineages entering at `t`. -/
theorem numMerges_three (wait : ℕ → ℝ) (top : WithTop ℝ) (t : ℝ) :
    numMerges wait top 3 t 3 =
      if ((t + wait 3 : ℝ) : WithTop ℝ) < top then
        (if ((t + wait 3 + wait 2 : ℝ) : WithTop ℝ) < top then 2 else 1)
      else 0 := by
  rw [numMerges, numMerges, numMerges]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  by_cases h3 : ((t + wait 3 : ℝ) : WithTop ℝ) < top
  · rw [ite_eq_left ⟨by norm_num, h3⟩, ite_eq_left h3]
    by_cases h2 : ((t + wait 3 + wait 2 : ℝ) : WithTop ℝ) < top
    · rw [ite_eq_left ⟨le_rfl, h2⟩, ite_eq_left h2,
        ite_eq_right (fun h' => absurd h'.1 (by norm_num))]
    · rw [ite_eq_right (fun h' => h2 h'.2), ite_eq_right h2]
  · rw [ite_eq_right (fun h' => h3 h'.2), ite_eq_right h3]

end Topology

/-! ### The lineages and their taxa -/

section Lineages

variable {X : Type*} [DecidableEq X]

open TimedTree

/-- The taxa of the lineages `ls`, with repetitions. -/
def lineageTaxa (ls : List (TimedTree X)) : List X := ls.flatMap fun T => T.tree.leaves

/-- The lineages after the coalescence of the lineages at positions `i < j`. -/
theorem mergeLineages_eq {ls : List (TimedTree X)} {i j : ℕ} (hij : i < j) (hj : j < ls.length)
    (t : ℝ) : mergeLineages ls i j t =
      (ls.eraseIdx j).eraseIdx i ++ [ls[i].join ls[j] t] := by
  unfold mergeLineages
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]

omit [DecidableEq X] in
/-- A list is a permutation of its entries at `j` and at `i < j` followed by the rest. -/
theorem perm_eraseIdx_eraseIdx {ls : List (TimedTree X)} {i j : ℕ} (hij : i < j)
    (hj : j < ls.length) :
    List.Perm ls (ls[j] :: ls[i] :: (ls.eraseIdx j).eraseIdx i) := by
  have h1 := List.getElem_cons_eraseIdx_perm hj
  have hi : i < (ls.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have h2 := List.getElem_cons_eraseIdx_perm hi
  rw [List.getElem_eraseIdx_of_lt hi hij] at h2
  exact h1.symm.trans (List.Perm.cons _ h2.symm)

/-- A coalescence keeps the taxa of the lineages. -/
theorem lineageTaxa_mergeLineages_perm {ls : List (TimedTree X)} {i j : ℕ} (hij : i < j)
    (hj : j < ls.length) (t : ℝ) :
    List.Perm (lineageTaxa (mergeLineages ls i j t)) (lineageTaxa ls) := by
  have hp := (perm_eraseIdx_eraseIdx hij hj).flatMap_right fun T : TimedTree X => T.tree.leaves
  rw [lineageTaxa, lineageTaxa, mergeLineages_eq hij hj]
  refine List.Perm.trans ?_ hp.symm
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, join,
    GeneTree.leaves]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-- A coalescence of two lineages leaves one lineage less. -/
theorem length_mergeLineages {ls : List (TimedTree X)} {i j : ℕ} (hij : i < j)
    (hj : j < ls.length) (t : ℝ) : (mergeLineages ls i j t).length = ls.length - 1 := by
  rw [← List.length_map (f := TimedTree.tree), map_tree_mergeLineages,
    length_mergeTrees hij (by simpa using hj), List.length_map]

/-- Kingman's coalescent in one population reads the waiting times and the pairs only for at
most as many lineages as enter it. -/
theorem coalesceIn_congr {wait wait' : ℕ → ℝ} {pick pick' : ℕ → ℕ} (top : WithTop ℝ) :
    ∀ (steps : ℕ) (t : ℝ) (ls : List (TimedTree X)),
      (∀ n, 2 ≤ n → n ≤ ls.length → wait n = wait' n ∧ pick n = pick' n) →
      coalesceIn wait pick top steps t ls = coalesceIn wait' pick' top steps t ls
  | 0, _, _, _ => rfl
  | s + 1, t, ls, h => by
    rw [coalesceIn, coalesceIn]
    by_cases h2 : 2 ≤ ls.length
    · obtain ⟨hw, hp⟩ := h ls.length h2 le_rfl
      rw [hw, hp]
      split_ifs with hc
      · have hpr : (pairAt ls.length (pick' ls.length)).1 <
            (pairAt ls.length (pick' ls.length)).2 ∧
            (pairAt ls.length (pick' ls.length)).2 < ls.length :=
          pairOf_lt pick' h2
        refine coalesceIn_congr top s _ _ fun n hn hn' => h n hn ?_
        rw [length_mergeLineages hpr.1 hpr.2] at hn'
        omega
      · rfl
    · simp [h2]

/-- Kingman's coalescent in one population keeps the taxa of the lineages. -/
theorem lineageTaxa_coalesceIn_perm (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ∀ (steps : ℕ) (t : ℝ) (ls : List (TimedTree X)),
      (lineageTaxa (coalesceIn wait pick top steps t ls)).Perm (lineageTaxa ls)
  | 0, _, _ => List.Perm.refl _
  | s + 1, t, ls => by
    rw [coalesceIn]
    split_ifs with hc
    · have hp := pairOf_lt pick hc.1
      exact (lineageTaxa_coalesceIn_perm wait pick top s _ _).trans
        (lineageTaxa_mergeLineages_perm hp.1 hp.2 _)
    · exact List.Perm.refl _

/-- Kingman's coalescent does not add lineages. -/
theorem length_coalesceIn_le (wait : ℕ → ℝ) (pick : ℕ → ℕ)
    (top : WithTop ℝ) : ∀ (steps : ℕ) (t : ℝ) (L : List (TimedTree X)),
      (coalesceIn wait pick top steps t L).length ≤ L.length
  | 0, _, _ => le_rfl
  | s + 1, t, L => by
    rw [coalesceIn]
    split_ifs with h
    · have hp : (pairAt L.length (pick L.length)).1 < (pairAt L.length (pick L.length)).2 ∧
          (pairAt L.length (pick L.length)).2 < L.length := pairOf_lt pick h.1
      exact (length_coalesceIn_le wait pick top s _ _).trans
        (by rw [length_mergeLineages hp.1 hp.2]; omega)
    · exact le_rfl

/-- Above the root, all the lineages coalesce into one. -/
theorem length_coalescePopulation_top (wait : ℕ → ℝ) (pick : ℕ → ℕ) (t : ℝ)
    {ls : List (TimedTree X)} (hls : ls ≠ []) :
    (coalescePopulation wait pick ⊤ t ls).length = 1 := by
  have h1 := List.length_pos_iff.2 hls
  unfold coalescePopulation
  rw [← List.length_map (f := TimedTree.tree), map_tree_coalesceIn,
    numMerges_top _ _ _ (by omega), length_runMerges _ (by rw [List.length_map]; omega),
    List.length_map]
  omega

end Lineages

/-! ### Kingman's coalescent in one population keeps lineages built -/

section Built

variable {X : Type*} [DecidableEq X]

/-- Lineages present at height `t`: built trees with roots no higher than `t`, each satisfying
`P`, with distinct taxa. -/
def BuiltLineagesAt (P : TimedTree X → Prop) (ls : List (TimedTree X)) (t : ℝ) : Prop :=
  (∀ T ∈ ls, T.Built ∧ T.rootHeight ≤ t ∧ P T) ∧ (lineageTaxa ls).Nodup

/-- A coalescence at a height `t' ≥ t` of lineages present at `t` gives lineages present at `t'`,
when `P` holds for every join at `t'`. -/
theorem BuiltLineagesAt.mergeLineages {P : TimedTree X → Prop} {ls : List (TimedTree X)}
    {t t' : ℝ} (h : BuiltLineagesAt P ls t) {i j : ℕ} (hij : i < j) (hj : j < ls.length)
    (htt' : t ≤ t')
    (hP : ∀ u v : TimedTree X, P u → P v → Disjoint u.tree.leafSet v.tree.leafSet →
      u.rootHeight ≤ t' → v.rootHeight ≤ t' → P (u.join v t')) :
    BuiltLineagesAt P (Phylogenetics.mergeLineages ls i j t') t' := by
  have hnd := (perm_eraseIdx_eraseIdx hij hj).flatMap_right
    (fun T : TimedTree X => T.tree.leaves) |>.nodup_iff.1 h.2
  simp only [List.flatMap_cons] at hnd
  rw [List.nodup_append, List.nodup_append] at hnd
  have hdisj : Disjoint ls[i].tree.leafSet ls[j].tree.leafSet := by
    rw [Finset.disjoint_left]
    intro a hai haj
    rw [GeneTree.mem_leafSet] at hai haj
    exact hnd.2.2 a haj a (List.mem_append_left _ hai) rfl
  refine ⟨fun T hT => ?_, (lineageTaxa_mergeLineages_perm hij hj t').nodup_iff.2 h.2⟩
  rw [mergeLineages_eq hij hj] at hT
  rcases List.mem_append.1 hT with hT | hT
  · have hT' : T ∈ ls := List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hT)
    exact ⟨(h.1 T hT').1, (h.1 T hT').2.1.trans htt', (h.1 T hT').2.2⟩
  · rw [List.mem_singleton] at hT
    subst hT
    have hi := h.1 ls[i] (List.getElem_mem _)
    have hj' := h.1 ls[j] (List.getElem_mem _)
    exact ⟨.join hi.1 hj'.1 hdisj (hi.2.1.trans htt') (hj'.2.1.trans htt'),
      (TimedTree.rootHeight_join _ _ _).le,
      hP _ _ hi.2.2 hj'.2.2 hdisj (hi.2.1.trans htt') (hj'.2.1.trans htt')⟩

/-- Kingman's coalescent in one population keeps the lineages built when the waiting times are
nonnegative and `P` holds for every join at a height of at least `t₀`: they leave the population
no higher than its top, with the same taxa. -/
theorem coalesceIn_builtLineagesAt {wait : ℕ → ℝ} (hw : ∀ n, 0 ≤ wait n) (pick : ℕ → ℕ)
    (top : WithTop ℝ) {P : TimedTree X → Prop} {t₀ : ℝ}
    (hP : ∀ u v : TimedTree X, ∀ s, P u → P v → Disjoint u.tree.leafSet v.tree.leafSet →
      u.rootHeight ≤ s → v.rootHeight ≤ s → t₀ ≤ s → P (u.join v s)) (steps : ℕ) {t : ℝ}
    {ls : List (TimedTree X)} (h : BuiltLineagesAt P ls t) (ht₀ : t₀ ≤ t)
    (ht : (t : WithTop ℝ) ≤ top) :
    ∃ t' : ℝ, (t' : WithTop ℝ) ≤ top ∧ BuiltLineagesAt P (coalesceIn wait pick top steps t ls) t' ∧
      List.Perm (lineageTaxa (coalesceIn wait pick top steps t ls)) (lineageTaxa ls) := by
  induction steps generalizing t ls with
  | zero => exact ⟨t, ht, h, List.Perm.refl _⟩
  | succ s ih =>
    rw [coalesceIn]
    split_ifs with hc
    · have hp := pairOf_lt pick hc.1
      have htt : t ≤ t + wait ls.length := le_add_of_nonneg_right (hw _)
      obtain ⟨t', ht', h', hperm⟩ := ih (h.mergeLineages hp.1 hp.2 htt
        (fun u v hu hv hd hut hvt => hP u v _ hu hv hd hut hvt (ht₀.trans htt)))
        (ht₀.trans htt) hc.2.le
      exact ⟨t', ht', h', hperm.trans (lineageTaxa_mergeLineages_perm hp.1 hp.2 _)⟩
    · exact ⟨t, ht, h, List.Perm.refl _⟩

end Built

end Phylogenetics
