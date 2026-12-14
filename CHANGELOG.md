# Changelog

## 0.8.0

The divide and conquer framework of Quartet MaxCut (Snir, Rao 2010; its weighted form, Avni, Cohen,
Snir 2015): the quartet graph of good and bad edges, the four cases of a quartet after a split, and the
join of two subproblems at their artificial taxa. It comes from lean4-tree-qmc (`TreeQmc/Framework.lean`
and the graph of `TreeQmc/QuartetGraph.lean`), where the declarations are in the namespace `TreeQmc`;
here they are in `Phylogenetics.Amalgamation`, with the names that changed listed below.

- `Phylogenetics/Tree/Amalgamation/Cases.lean`: `Satisfied`, `Violated`, `Unaffected`
  (`TreeQmc.Untouched`), `Deferred`; `quartet_cases` (`TreeQmc.supp_quartet_cases`), `discard`
  (`TreeQmc.supp_discard`), `eq_of_card_le_three` (`TreeQmc.main_recursion_base`).
- `Phylogenetics/Tree/Amalgamation/Graph.lean`: `badEdge`, `goodEdge`, `cutObjective`,
  `badEdge_goodEdge_single`. `TreeQmc.main_three_quartets` is `card_treesOn`.
- `Phylogenetics/Tree/Amalgamation/Conquer.lean`: `liftSide`, `mem_liftSide`, `liftSide_compl`, `toSide`
  (the private `proj` there) with `toSide_of_mem`, `toSide_of_not_mem`, `toSide_eq_some`,
  `toSide_eq_none`, `conquer`, `conquer_spec` (`TreeQmc.main_conquer`). New: the reading of a quartet
  tree in a subproblem (`IsLift`, `IsLift.taxa`, `exists_isLift`, `toSide_injOn`), the quartets the join
  displays (`displays_image_liftSide`, `displays_conquer_left`, `displays_conquer_right`), and the star
  tree (`starTree`, `mem_starTree`, `isUnrootedTree_starTree`).

## 0.7.0

Kingman's coalescent and the multispecies coalescent with coalescence times, on timed gene trees, with the
marginalization of the multispecies coalescent with times, the law of the topology of its gene tree, and the
measure theory and probability they use. All but the law of the topology come from lean4-wastral
(`Wastral/Length/MSCTimes/`, `Wastral/Length/TimedTree.lean`, the general parts of
`Wastral/Length/Coalescent.lean`, `Wastral/Length/Proposition3/Measurable.lean` and `Wastral/Basic/`), where the
declarations were in the namespace `Wastral` (`Wastral.mscGeneTree`, `Wastral.TimedTree.Built`, …); here they are in
`Phylogenetics`, with the names that changed listed below.

- `Phylogenetics/Tree/GeneTree/Timed.lean`, `TimedPaths.lean`, `TimedInduce.lean`: timed gene trees
  (`Phylogenetics.TimedTree`, `TimedTree.join`, `TimedTree.mrcaHeight`, `TimedTree.parentHeight`,
  `TimedTree.rootHeight`, `TimedTree.Built`, `TimedTree.lower`, `TimedTree.profile`), the lengths of their paths
  (`TimedTree.Built.sum_path`, `TimedTree.Built.sum_pair`, `TimedTree.Built.sum_path_fun`,
  `TimedTree.Built.sum_side_fun`), and the timed tree induced on a set of taxa (`TimedTree.induce`,
  `TimedTree.Built.induce_spec`, `TimedTree.induceAlong`, `TimedTree.induce_lower`). `Phylogenetics/Tree/GeneTree/Basic.lean`:
  `GeneTree.leafSet_nonempty`, `GeneTree.nonempty_of_mem_clusters`, `GeneTree.singleton_mem_clusters`, and gene trees
  form a countable type.
- `Phylogenetics/Coalescent/Times/`: Kingman's coalescent with coalescence times in one population (`coalesceIn`,
  `coalescePopulation`, `popRun`, with the waiting times and pairs of `popLaw`; Kingman 1982), forests of timed lineages
  and their restriction to marked taxa (`forestObs`, `restrictLineages`), their measurability (`GoodForest`), the law of
  the coalescent on a forest (`kingmanLaw`), its consistency under sampling (`popLaw_map_restrictLineages_popRun`), and
  two populations one above the other (`kingmanLaw_bind_kingmanLaw`). `kingmanLaw` and the theorems on it are stated
  for forests on any finite set of taxa; lean4-wastral had them on four taxa.
- `Phylogenetics/MSC/Times/`: the multispecies coalescent with coalescence times (Rannala, Yang 2003): `MSCSources`,
  `mscSourcesLaw`, `speciesHeight`, `populationTop`, `mscLineages`, `mscGeneTree`, the validity of the gene tree
  (`mscGeneTree_spec`), its measurability (`goodForest_mscLineages`), and its marginalization:
  `SpeciesTree.IsInducedAlong`, `SpeciesTree.restrict_isInducedAlong`, `SpeciesTree.IsInducedAlong.identDistrib_profile`
  and `SpeciesTree.identDistrib_profile_restrict`, the timed form of `SpeciesTree.rootedDist_restrict`. lean4-wastral
  proved the marginalization to four taxa (`Wastral.marginal_quartet`).
- `Phylogenetics/MSC/Times/Topology.lean`, `Phylogenetics/Coalescent/Times/Topology.lean`,
  `Phylogenetics/Coalescent/Times/DeathProcess.lean`: the bridge between the multispecies coalescent with
  coalescence times and `SpeciesTree.rootedDist` (`docs/CONVENTIONS.md`, Section 4). With one lineage per
  taxon, the clusters of the gene tree `mscGeneTree σ` have the law `σ.rootedDist id`, for every species tree
  `σ` (`SpeciesTree.mscSourcesLaw_clusters_mscGeneTree`,
  `SpeciesTree.measureReal_clusters_mscGeneTree`, `SpeciesTree.map_clusters_mscGeneTree`), and its unrooted
  topology the law `σ.unrootedDist id` (`SpeciesTree.mscSourcesLaw_unroot_clusters_mscGeneTree`). Population by
  population, the clusters of the forest leaving the population of a cluster `A` have the law
  `forestDist σ.clusters σ.length id A` (`SpeciesTree.measure_clusters_mscLineages`). In one population, the
  clusters of a forest of timed lineages form a forest whose roots are the taxa sets of its trees
  (`isForest_forestObs`, `roots_forestObs`), and `kingmanLaw` on them is `kingmanTransition`, or
  `kingmanAbsorption` above the root (`kingmanLaw_clusters`, `kingmanLaw_top_clusters`), by the first step of
  the pure death process against an exponential waiting time (`intervalIntegral_deathProb`,
  `lintegral_deathProb_expMeasure`, `continuous_deathProb`).
- What the bridge uses in the modules that exist: `GeneTree.laminar_clusters`, `IsForest.sum_merges`,
  `kingmanAbsorption_of_card_roots_le_one`, `ProbabilityTheory.measure_biInter_eq_prod_of_dependsOn`, and the
  identities of Tavaré's coefficients `sum_tavareCoeff_eq_zero` and `tavareCoeff_pred`, which were private (the
  first as `tavare_sum_eq_zero`).
- `Phylogenetics/ForMathlib/MeasureTheory/CountablePiecewise.lean`, `MeasureTheory/WithTop.lean`,
  `Probability/Distributions/Exponential.lean`, `Probability/Independence/Pi.lean`, `Probability/UniformOn.lean`, in
  Mathlib's namespaces: functions defined piecewise on countably many measurable pieces, the tails, memorylessness and
  thinning of exponential laws, independence under product measures, and integrals against uniform laws.

The area `Coalescent` of `scripts/layers.toml` imports `ForMathlib`. No declaration of the library changed its name or
its statement.

### Names from lean4-wastral

Every other declaration keeps its name, with `Phylogenetics` for `Wastral`.

| In lean4-wastral | Here |
| --- | --- |
| `Wastral.restrictForest`, and the theorems with `restrictForest` in their names | `Phylogenetics.restrictLineages`, with `restrictLineages` in their names |
| `Wastral.TimedTree.top`, `top_leaf`, `top_join`, `top_lower`, `Built.height_le_top` | `Phylogenetics.TimedTree.rootHeight`, `rootHeight_leaf`, `rootHeight_join`, `rootHeight_lower`, `Built.height_le_rootHeight` |
| `Wastral.TimedTree.Built.mrcaHeight_le_top` | `Phylogenetics.TimedTree.mrcaHeight_le_rootHeight` |
| `Wastral.TimedTree.leafSet_nonempty`, `nonempty_of_mem_clusters`, `singleton_mem_clusters`, `Wastral.geneTree_leafSet_nonempty`, `Wastral.geneTree_nonempty_of_mem_clusters` | `Phylogenetics.GeneTree.leafSet_nonempty`, `nonempty_of_mem_clusters`, `singleton_mem_clusters` |
| `Wastral.joinOpt` | `Phylogenetics.TimedTree.joinOpt` |
| `Wastral.Realizable` and its theorems | `Phylogenetics.ForestObs.Realizable` and its theorems |
| `Wastral.speciesHeight_child` | `Phylogenetics.speciesHeight_add_length` |
| `Wastral.mscLineages_perm` | `Phylogenetics.lineageTaxa_mscLineages_perm` (its second part) |
| `Wastral.measurableSet_coe_lt_top` | `Measurable.measurableSet_coe_lt` |
| `Wastral.lintegral_uniformOn_fin` | `ProbabilityTheory.lintegral_uniformOn_fin` |
| `Finset.measurable_inf'_real` | `Finset.measurable_inf'`, for any measurable infimum |
| `Wastral.preimageEmb e C` | Mathlib's `Finset.preimage C e e.injective.injOn` |
| `Wastral.quartetForestLaw`, `Wastral.quartetForestLaw_eq`, `Wastral.profile_restrictQuartet_mscGeneTree` | `Phylogenetics.restrictedForestLaw`, `Phylogenetics.restrictedForestLaw_eq`, `Phylogenetics.profile_induceAlong_mscGeneTree`, along any embedding |

## 0.6.2

Module documentation only: `Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet`, `Phylogenetics.NMSC.Generic`
and `Phylogenetics.NMSC.ChoiceMetric` name their source, lean4-phylo-tree-of-blobs, with its link. No
declaration or statement changed.

## 0.6.1

`RootedNetwork.isGenericNull_nmscCF_eq` takes the instance `[DecidableEq X]` of its context, as `nmscCF` does,
instead of the classical one: a repository that applies it under its own instance needs no conversion. Its
statement is otherwise the same.

## 0.6.0

Null sets of numerical parameters, and the analytic argument for generic parameters, which the papers of
both hubs use:

- `Phylogenetics/ForMathlib/Analysis/AnalyticZeroSet.lean`: the zero set of a real analytic function on
  `ι → ℝ` or `(ι → ℝ) × (κ → ℝ)` that is not identically zero is null, for Lebesgue measure and for
  products of measures with atoms at `0` (`AnalyticOnNhd.prod_pi_volume_setOf_eq_zero`,
  `AnalyticOnNhd.measure_pi_setOf_eq_zero` and the others of the module). From lean4-phylo-tree-of-blobs, whose module
  `TreeOfBlobs.ForMathlib.Analysis.AnalyticZeroSet` it replaces, with the same declarations.
- `Phylogenetics/NMSC/Generic.lean`: `RootedNetwork.IsGenericNull.mono`, `.union`, `.iUnion` and
  `RootedNetwork.isGenericNull_empty`; `coordMetric_self`; `RootedNetwork.isGenericNull_of_analyticOnNhd`
  and `RootedNetwork.isGenericNull_nmscCF_eq` (Allman, Baños, Mitchell, Rhodes 2023, proof of Theorem 1).
  From lean4-phylo-tree-of-blobs (`TreeOfBlobs/General.lean`), lean4-allman2023 (`Allman2023/FourTaxa/GenericCF.lean`,
  where the last three were `Allman2023.coordMetric_self`, `Allman2023.isGenericNull_of_analyticOnNhd`
  and `Allman2023.isGenericNull_nmscCF_eq`) and lean4-banos2019.
- `Phylogenetics/NMSC/ChoiceMetric.lean`: `RootedNetwork.isWeakMetric_choiceNetworkMetric` and
  `RootedNetwork.nmscCF_choiceMetric_eq_third_of_nonneg`, the case of every correlation of
  `RootedNetwork.nmscCF_choiceMetric_eq_third`. From lean4-phylo-tree-of-blobs (`TreeOfBlobs/General.lean`).

No declaration of the library changed its name or its statement.

## 0.5.0

Semidirected networks, in `Phylogenetics/Network/Semidirected.lean`: the structure `Phylogenetics.SemidirectedNetwork`
(a multigraph whose hybrid edges keep their direction, with a labelling of the taxa), the suppression of the root of a
rooted network (`RootedNetwork.unrootAt`), the renaming of taxa (`RootedNetwork.renameTaxa`), the part of a network
below the least stable ancestor of all its taxa on the taxa themselves (`RootedNetwork.lsaPlus`), and the semidirected
network `N⁻` of a binary phylogenetic network with its parameters (`RootedNetwork.semidirected`,
`RootedNetwork.semidirectedMetric`; Baños 2019, Definitions 5 and 6; Allman, Baños, Mitchell, Rhodes 2023,
Definition 5). They come from lean4-allman2023, which uses them from here.

`RootedNetwork.belowNetwork_outdegree_le`, `HasPathAvoiding.suffix_of_not_hasPathAvoiding`,
`IsStableAncestor.target_of_unique`, `lsaNetwork_outdegree_root_ne_one` and `lsaNetwork_outdegree_root` are in the new
module, in the area of networks, instead of `Phylogenetics.NMSC.InducedParams`, which imports it. No declaration changed
its name or its statement.

## 2026-11-21: the layout of new repositories

The library does not change: it stays at 0.4.1, and the train's pin of `Phylogenetics` does not move.

A new paper's repository has the layout of formalize-math-paper (`docs/CONVENTIONS.md`, Sections 2 and 3): its code
in `<Root>/` (`Basic/`, `External/`, `Defs.lean` and the paper's sections), its Palomar submission in
`palomar/<Paper>/` (the modules `<Paper>.Challenge` and `<Paper>.Solution`, the Challenge's theorems in the namespace
`<Paper>Challenge`), and its documents, the private `NEXT.md` among them, in `docs/<Paper>/`. `<Paper>` is the
catalog's root, unless the entry states another in the new, optional field `paper`: SNaQ's repository will have
`Snaq/` and `palomar/Snaq/`. The lakefile declares the library `Palomar` after the code's library, since Lake gives a
module to the last library whose patterns match it. Papers on one topic may share a repository: their entries give
the same `repo` and `root`, each paper has a name of its own, and the code is in `<Root>/Common/` and one
`<Root>/<Paper>/` per paper. A `paper` is unique across the hubs and is no other repository's root. The repositories
made earlier keep their layout.

- `scripts/collection.py` reads and checks `paper`, and the entries that share a repository. `scripts/status.py check`
  scans a shared repository once, accepts a repository's Palomar submissions, and fails on one named as another
  repository's root or module root, or as another paper, and on a library declared after `Palomar` whose patterns
  match its modules.
- `scripts/new_paper.py` scaffolds the layout of one paper. It starts a repository with its first paper, and refuses
  one that exists: a paper joins a repository by hand.

## 0.4.1

The library moves to Lean and Mathlib `v4.37.0-rc1`. No declaration changed its name or its statement. The proofs
follow Mathlib's changes: the renamed lemmas (`Finset.ne_empty_iff_nonempty`, `Finset.singleton_nonempty`,
`Real.exp_natCast_mul`, `smul_apply`; `Finset.sup_eq_union` is now a syntactic equality), `Set.Iio` in
`SimpleGraph.Walk.IsCycle.getVert_injOn'`, and the stricter elaboration of set notation.

## 0.4.0

The library's areas import one another without a cycle, and `scripts/check_layers.py`, with the areas in
`scripts/layers.toml`, keeps them so: graphs and trees at the bottom, networks above both, the coalescent above trees,
and the network multispecies coalescent above networks and the coalescent. Each area could become a Lake package of its
own. No declaration changed its name or its statement.

The repository is also the root of the collection of formalizations that require it: the registry of its repositories,
the shared foundations, the conventions, the workflow and the tools (`collection/`, `docs/`, `scripts/*.py`).

### Module paths

| Earlier | Now |
| --- | --- |
| `Phylogenetics.Hierarchy.Small` | `Phylogenetics.MSC.Small` |
| `Phylogenetics.Hierarchy.Classify` | `Phylogenetics.MSC.Classify` |
| `Phylogenetics.Hierarchy.Shapes` | `Phylogenetics.MSC.Shapes` |
| `treeOfBlobs_isUnrootedTree`, in `Phylogenetics.Tree.Splits` | the same theorem, in `Phylogenetics.Network.CutHierarchy` |

## 0.3.1

### New results

- The Splits Equivalence Theorem (Semple, Steel 2003, Theorem 3.1.4), for `X`-trees as Mathlib graphs: a collection of
  `X`-splits is the split system of an `X`-tree exactly when its splits are pairwise compatible
  (`SplitsEquivalence.exists_xTree_iff`), and the `X`-tree is unique up to isomorphism (`SplitsEquivalence.xTree_unique`),
  in `Phylogenetics/Tree/SplitsEquivalence.lean`, with what it uses on trees and laminar families in
  `Phylogenetics/Tree/XTree.lean`.

## 0.3.0

The library moves to Lean and Mathlib `v4.36.0-rc1`, and gains directed multigraphs, general rooted
networks, unrooted trees as split families, and the network multispecies coalescent on general networks.
The modules are reorganized by topic. Declarations keep their names
except for those listed below.

### New results

The library holds definitions and general results, each acknowledged to its source.

- The term-based coalescent is the general one at correlation `0` (`Net.geneTreeDist_toRootedNetwork`,
  `Net.nmscCF_toRootedNetwork`), and the multispecies coalescent is the general one on a tree
  (`SpeciesTree.rootedDist_eq_geneTreeDist`). The tool is gluing a network from pieces
  (`NMSC.IsGlued.rootDist_eq`).
- Induced parameters and the induced coalescent (`NMSC.nmscCF_inducedNetwork`).
- A binary digraph with edge-disjoint cycles is level-1 in the sense of its blobs
  (`MetricDigraph.isLevelOne_ofBinary`).
- The displayed tree model, with the mixture at `ρ = 1` (`RootedNetwork.nmscCF_rho_one`,
  `RootedNetwork.one_sub_exp_le_sub_nmscCF_rho_one`).
- Counts and probabilities of displayed quartet trees (`quartetCount`, `displayCF`).
- Neighbor joining (`NJ.isExactBuilder_nj`), Buneman's four-point theorem (`FourPoint.isFourPoint_iff`), and the ASTRAL
  dynamic program (`astralTree_isAstralOptimal`).

### Module paths

| Earlier | Now |
| --- | --- |
| `Phylogenetics.Defs` | `Phylogenetics.Network.Level1.Defs` (networks and cycles), `Phylogenetics.NMSC.Level1.Defs` (the coalescent on them, metric cycles), `Phylogenetics.Network.Level1.CyclicOrder` (`SameCyclicOrder`), `Phylogenetics.Hierarchy.Defs` (`geneTreeDisplays`), `Phylogenetics.Coalescent.Defs` (`forestBelow`) |
| `Phylogenetics.MSC.Defs` | `Phylogenetics.Coalescent.Defs` (Kingman's coalescent, `roots`, `sampledForest`), `Phylogenetics.Hierarchy.Defs` (`childClusters`, `unroot`), `Phylogenetics.Hierarchy.SpeciesTree` (`SpeciesTree`), `Phylogenetics.MSC.Defs` (the model) |
| `Phylogenetics.MSC.Notions` | `Phylogenetics.Hierarchy.Defs` (`restrictClusters`, `restrictSplits`), `Phylogenetics.Hierarchy.SpeciesTree` (`SpeciesTree.restrict`), `Phylogenetics.Coalescent.Defs` (`singletonForest`, `coalescenceProb`), `Phylogenetics.MSC.Defs` (`rootedTripleProb`) |
| `Phylogenetics.MSC.Basic` | `Phylogenetics.Hierarchy.Defs` (`IsHierarchy`), `Phylogenetics.Hierarchy.Basic` (children of a cluster), `Phylogenetics.Hierarchy.SpeciesTree`, `Phylogenetics.MSC.Basic` |
| `Phylogenetics.MSC.Relabel` | `Phylogenetics.Coalescent.Relabel` (`relabelFamily`, Kingman's coalescent), `Phylogenetics.MSC.Relabel` (the model) |
| `Phylogenetics.MSC.Marginal` | `Phylogenetics.Coalescent.Lump` (`restrictForest`, lumpability, `unroot_restrictForest`), `Phylogenetics.MSC.Marginal` (the model) |
| `Phylogenetics.MSC.History` | `Phylogenetics.Coalescent.BinaryForest` (`IsBinaryForest`), `Phylogenetics.MSC.History` |
| `Phylogenetics.Hierarchy.Basic` | `Phylogenetics.Hierarchy.Basic` (hierarchies), `Phylogenetics.Hierarchy.SpeciesTree` (species trees) |
| `Phylogenetics.Hierarchy.Counts` | `Phylogenetics.Hierarchy.Defs` (`IsBinaryHierarchy`), `Phylogenetics.Hierarchy.Counts` |
| `Phylogenetics.Graph.*` | `Phylogenetics.Network.Level1.Digraph.*`. `Phylogenetics.Graph` is now general directed multigraphs. |
| `Phylogenetics.Cycle.*` | `Phylogenetics.NMSC.Level1.MetricCycle.*` |
| `Phylogenetics.CyclicOrder` | `Phylogenetics.Network.Level1.CyclicOrder` |
| `Phylogenetics.NMSC.*` | `Phylogenetics.NMSC.Level1.*`, except `Instance`: `Phylogenetics.NMSC.Level1.MetricCycle.Instance`. `Phylogenetics.NMSC` is now the coalescent on general networks. |
| `Phylogenetics.NMSC.Basic` | `Phylogenetics.Coalescent.BinaryForest` (`IsGoodForest`, `forestBelow_union`), `Phylogenetics.Coalescent.Relabel`, `Phylogenetics.NMSC.Level1.Basic` |
| `Phylogenetics.Tree.*` | `Phylogenetics.Tree.GeneTree.*`. `Phylogenetics.Tree` is now unrooted trees as split families. |

### Deprecated names

Each of these is an alias of the name after it, with `@[deprecated (since := "2026-10-31")]`.

| Deprecated | Use |
| --- | --- |
| `IsGood` | `IsGoodForest` |
| `isGood_empty` | `isGoodForest_empty` |
| `isGood_singletons` | `isGoodForest_singletons` |
| `IsGood.union` | `IsGoodForest.union` |
| `IsGood.relabel` | `IsGoodForest.relabel` |
| `isGood_forestBelow` | `isGoodForest_forestBelow` |
| `kingmanTransition_support_isGood` | `kingmanTransition_support_good` |
| `kingmanAbsorption_support` | `kingmanAbsorption_support_good` |
| `model_IsBinaryForest` | `IsBinaryForest` |
| `model_isBinaryForest_merge` | `isBinaryForest_merge` |
| `model_isBinaryForest_of_jumpMatrix_pow` | `isBinaryForest_of_jumpMatrix_pow` |
| `lineages_singletons` | `lineages_image_singleton` |
| `lineages_relabel` | `lineages_relabelFamily` |
| `relabel_union` | `relabelFamily_union` |
| `relabel_roots` | `roots_relabelFamily` |
| `kingmanTransition_relabel` | `kingmanTransition_relabelFamily` |
| `kingmanAbsorption_relabel` | `kingmanAbsorption_relabelFamily` |
| `kingmanTransition_row_sum` | `kingmanTransition_sum` |
| `kingmanAbsorption_row_sum` | `kingmanAbsorption_sum` |
| `absorb_mem_unroot`, `classify_mem_unroot` | `mem_unroot` |
| `classify_compl_mem_unroot` | `compl_mem_unroot` |
| `classify_mem_relabelFamily` | `mem_relabelFamily` |
| `classify_mem_rootings5` | `mem_rootings5` |
| `absorb_card_roots_singletonForest` | `card_roots_singletonForest` |
| `absorb_roots_singletonForest` | `roots_singletonForest` |

`isGoodForest_iff_binaryHierarchy` and `IsBinaryHierarchy` state the binary condition by "the union of two
disjoint clusters"; `isBinaryHierarchy_iff_card_childClusters` gives the form with two children.
