# Changelog

## 0.9.0

What the papers of the collection copied from the library, re-proved on its definitions, or reached with
`import all`: the steps of the library's proofs, public under names of their own, and the lemmas on the
library's definitions that the papers proved, each acknowledged to its repository. Also nearest neighbor
interchanges, the dynamic program over allowed clusters for any weight of tripartitions, substitution
models and the law of a site pattern on a tree, and the general mathematics that two repositories or more
share. The divide and conquer framework of Quartet MaxCut leaves the library, for lean4-phylo-qmc.

### The framework of Quartet MaxCut, in lean4-phylo-qmc

The modules below are deleted here and go to lean4-phylo-qmc, the library `PhyloQmc`, with the names of
their declarations (`Phylogenetics.Amalgamation.Satisfied`, `quartet_cases`, `badEdge`, `conquer_spec`,
…). A repository that uses them requires lean4-phylo-qmc and imports the new modules.

| Module of 0.8.0 | Module in lean4-phylo-qmc |
| --- | --- |
| `Phylogenetics.Tree.Amalgamation.Cases` | `PhyloQmc.Amalgamation.Cases` |
| `Phylogenetics.Tree.Amalgamation.Graph` | `PhyloQmc.Amalgamation.Graph` |
| `Phylogenetics.Tree.Amalgamation.Conquer` | `PhyloQmc.Amalgamation.Conquer` |

The star tree stays in the library: `Amalgamation.starTree`, `Amalgamation.mem_starTree` and
`Amalgamation.isUnrootedTree_starTree` are `Phylogenetics.starTree`, `Phylogenetics.mem_starTree` and
`Phylogenetics.isUnrootedTree_starTree`, in `Phylogenetics/Tree/Star.lean`.

### New modules

- `Phylogenetics/Tree/Star.lean`: the star tree (`starTree`, `mem_starTree`, `isUnrootedTree_starTree`), and
  on at least two taxa its sides, all the singletons and their complements (`starTree_eq_of_two_le`,
  `mem_starTree_of_two_le`), the form of the star trees of lean4-astral-ii (`AstralII/Trees.lean`) and
  lean4-astral-iii (`AstralIII/Polytree.lean`).
- `Phylogenetics/Tree/NNI.lean`: nearest neighbor interchanges on unrooted binary trees, the four subtrees
  around an internal edge (`IsNNIQuad`), the move (`nni`, `mem_nni`), the relation (`IsNNI`) and the
  neighbors of a tree (`nniNeighbors`, `mem_nniNeighbors`); a move keeps a tree binary and changes it
  (`IsBinaryTree.nni`, `IsNNI.isBinaryTree`, `IsBinaryTree.of_mem_nniNeighbors`, `IsNNIQuad.nni_ne`). From
  lean4-aster (`Aster/Search/NNI.lean`, in the namespace `Aster`, with `Phylogenetics.IsBinaryTree.nni`);
  `nniNeighbors` after lean4-astral-pro2 (`AstralPro2/Search/NNI.lean`).
- `Phylogenetics/Tree/RobinsonFoulds.lean`: the sides of the internal edges of a binary tree
  (`card_internalSides`, from lean4-phylo-tree-of-blobs, `TreeOfBlobs/TreeCounts.lean`;
  `IsBinaryTree.card_internalSides_eq`, `internalSides_sdiff_internalSides`), the false negative rate and the
  normalized Robinson–Foulds distance over ℚ (`fnRate`, `nrfDistance`; lean4-astral-iii,
  `AstralIII/Evaluation.lean`, where the second is `nrf`), their real values (`cast_fnRate`,
  `cast_nrfDistance`; lean4-astral-multi, `AstralMulti/Evaluation.lean`), and their equality on binary trees
  (`fnRate_eq_nrfDistance`, astral-multi's name; astral-iii's `fn_eq_nrf`). lean4-tree-qmc
  (`TreeQmc/Evaluation.lean`) and lean4-qmc (`Qmc/Evaluation.lean`) state the same rates.
- `Phylogenetics/Tree/GeneTree/Vertices.lean` and `Phylogenetics/Tree/GeneTree/Quartets.lean`: the vertices
  of a gene tree as paths from the root (`GeneTree.subtreeAt`, `GeneTree.leafSetAt`, `GeneTree.addrOf`,
  `GeneTree.internalVertices`, `GeneTree.lca`, `GeneTree.offPath`, `GeneTree.pathSum`), and the quartets a
  gene tree displays through them (`GeneTree.displays_iff_of_lca`, `GeneTree.displays_trichotomy`,
  `GeneTree.exists_geneTree_of_isBinaryTree`, `GeneTree.isHierarchy_clusters`,
  `GeneTree.isBinaryTree_unroot_clusters`). From lean4-tree-qmc (`TreeQmc/Foundations/Vertices.lean`,
  `Quartets.lean`), under their names; `GeneTree.isBinaryHierarchy_clusters` from lean4-astral-ii
  (`AstralII/Trees.lean`). tree-qmc's `GeneTree.nonempty_leafSet` is the library's
  `GeneTree.leafSet_nonempty`.
- `Phylogenetics/Models/`, a new area of `scripts/layers.toml`, which imports `ForMathlib` and `Trees`:
  - `Distribution.lean`: probability distributions on a finite set (`IsDist`, from lean4-phylo-network,
    `PhyloNetwork/Testing/IID.lean`, with `IsDist.toPMF`) and positive ones (`IsPosDist`, lean4-caster's
    `IsPosDistribution`), with `isDist_iff_mem_range_weights`, the bridge to Mathlib's
    `Convexity.StdSimplex`. lean4-caster's `IsDistribution` is `IsDist`.
  - `Substitution.lean`: nucleotides (`Nucleotide`, `Nucleotide.IsPurine`, `Nucleotide.sum_univ`), rate
    matrices and their transition matrices (`IsRateMatrix`, `transition`, `transition_of_rate`,
    `IsStationary`, `IsReversible`), and the models JC69, F81, F84, TN93, K81 and GTR (`jc69Rate`, `IsJC69`,
    `f81Rate`, `IsF81`, `f84Rate`, `IsF84`, `tn93Rate`, `IsTN93`, `k81Rate`, `IsK81`, `gtrRate`, `IsGTR`).
  - `Pruning.lean`: Felsenstein's pruning recursion for the law of a site pattern (`siteLaw_cond`,
    `siteLaw_sum_eq_cond`, `siteLaw_cond_restrict` and the other `siteLaw_*` declarations).
  - `SiteLaw.lean`: the law of a site pattern on a quartet tree and on a rooted tree (`quartetPatternProb`,
    `quartetPairProb`, `treePatternProb`, `treePairProb`), its marginal on a set of leaves
    (`treePatternProb_marginal`), and its independence of the root for a reversible model
    (`treePatternProb_quartet`).

  From lean4-caster (`Caster/Foundations/Substitution.lean`, `SiteLaw.lean`, and `SiteLawAux.lean` for
  `Pruning.lean`), under their names; `Nucleotide.sum_univ` is caster's private `sum_nucleotide`.
- In `Phylogenetics/ForMathlib/`, in Mathlib's namespaces:
  - `Data/Finset/Card.lean`: `Finset.card_four_of_ne` (lean4-banos2019, `Banos2019/Basic/Data/Finset/Card.lean`;
    lean4-allman2011's `Finset.card_eq_four_of_ne`), `Finset.ne_of_card_four`, `Finset.ne_of_card_eq_five`,
    `Fintype.exists_card_eq_four` and `Fintype.eq_or_eq_or_eq_or_eq_of_card_eq_four` (lean4-allman2023,
    `Allman2023/Basic/Data/Finset/Card.lean`), `Finset.exists_eq_pair_of_mem`, `Finset.card_inter_pair`
    (lean4-qmc, `Qmc/Graph.lean`; lean4-caster's `cons_card_inter_pair`), `Finset.card_image_eq_of_iff`
    (lean4-nanuq, `GS.card_image_eq_of_iff`; lean4-astral-pro's `GeneTree.root_card_image_congr`).
  - `Data/Finset/Basic.lean`: `Finset.pair_eq_pair_iff` (lean4-astral, `Astral/Basic/Finset.lean`) and
    `Finset.mem_iff_of_subtype_eq` (lean4-allman2011, `Allman2011/Basic/Data/Finset/Basic.lean`).
  - `Data/Set/Card.lean`: `Set.ncard_setOf_eq_card_filter` (lean4-phylo-tree-of-blobs, `TreeOfBlobs/Defs.lean`;
    lean4-banos2019 for `Fin n`).
  - `Data/Fin/Basic.lean`: `Fin.add_one_ne_self` (lean4-nanuq, the private `CS.add_one_ne`).
  - `Data/Fin/VecNotation.lean`: `Matrix.injective_vecFour` (lean4-wastral's `injective_vecFour`, lean4-snaq's
    `injective_four`).
  - `Data/Matrix/Mul.lean`: `Matrix.le_vecMul` (lean4-snaq, `Snaq/Identifiability/Separation.lean`;
    lean4-camus).
  - `Algebra/BigOperators/List.lean`: `List.sum_map_eq_sum_range` (lean4-wastral,
    `Wastral/Length/MSCTimes/GoodForest.lean`), for any additive commutative monoid.
  - `Combinatorics/SimpleGraph/DeleteEdges.lean`: reachability after deleting edges, under lean4-nanuq's names
    (`SimpleGraph.Connected.reachable_or_reachable_deleteEdges`,
    `SimpleGraph.Connected.exists_adj_reachable_deleteEdges`, nanuq's `T34.exists_adj_reachable`;
    `SimpleGraph.reachable_deleteEdges_iso`, nanuq's `SGC.reachable_deleteEdges_iso`), and the library's
    form for one edge (`SimpleGraph.reachable_deleteEdges_singleton_iso`).
  - `Logic/Relation.lean`: acyclicity from a strictly increasing rank (`Relation.TransGen.lt_of_forall_lt`,
    `Relation.not_transGen_self_of_forall_lt`; lean4-gusfield2007, `Gusfield2007/Basic/Logic/Relation.lean`).
    `DirectedMultigraph.isAcyclic_of_rank` is proved from it.
  - `Probability/Distributions/Gaussian.lean`: the Gaussian tail and Mills' bound
    (`integral_Ioi_mul_exp_neg_sq_div_two`, `ProbabilityTheory.gaussianPDFReal_zero_one`,
    `ProbabilityTheory.gaussianReal_real_eq_setIntegral`, `ProbabilityTheory.hasDerivAt_gaussianPDFReal`,
    `ProbabilityTheory.tendsto_gaussianPDFReal_atTop`, `ProbabilityTheory.gaussianReal_real_Ioi_le_div`,
    `ProbabilityTheory.one_sub_cdf_gaussian_le_pdf_div`), from lean4-phylo-network
    (`PhyloNetwork/ForMathlib/Probability/GaussianTail.lean`) and lean4-wastral
    (`Wastral/External/BerryEsseen/IndicatorSolution.lean`).
  - `Analysis/SpecialFunctions/GibbsInequality.lean`: Gibbs' inequality (`Real.sub_le_mul_log_sub`, from
    lean4-phylo-network's private `QuartetTests.sub_le_mul_log_sub` and lean4-kane2017's `ent_mul_log_le`;
    `Real.prod_pow_le_prod_div_pow`, from lean4-phylo-tree-of-blobs).

### New declarations in existing modules

- `Phylogenetics/ForMathlib/Analysis/MatrixExponential.lean`: `t ↦ exp (t • Q)` as a semigroup of transition
  matrices (`Matrix.exp_add_smul`, `Matrix.exp_smul_nonneg`, `Matrix.exp_smul_eq_of_hasDerivAt`,
  `Matrix.exp_smul_mul_eq_mul_exp_smul`, `Matrix.exp_smul_mulVec_one`,
  `Matrix.vecMul_exp_smul_of_vecMul_eq_zero`, `Matrix.exp_smul_detailed_balance`), from lean4-caster
  (`Caster/Basic/MatrixExp.lean`). `kingmanTransition_add` and `kingmanTransition_nonneg` are proved from them.
- `Phylogenetics/ForMathlib/Probability/Distributions/Exponential.lean`:
  `ProbabilityTheory.integrable_exp_neg_mul_expMeasure`, `integral_expMeasure_ite_le`,
  `integral_expMeasure_ite_le_exp`, `integral_expMeasure_ite_lt_exp`, from lean4-wastral
  (`Wastral/Basic/Probability/ExponentialIntegrals.lean`), under their names.
- `Phylogenetics/Graph/`: the arcs joining two vertices and the vertices of a cycle
  (`DirectedMultigraph.Joins`, `Joins.symm`, `Joins.adjOn`, `adjOn_iff_exists_joins`, `cycleNodes`,
  `source_mem_cycleNodes`, `target_mem_cycleNodes`; lean4-banos2019's `Joins` and `cycleNodes`,
  lean4-allman2023's `Ends` and `arcVertices`); degrees as counts of arcs (`indegree_eq_card_filter`,
  `outdegree_eq_card_filter`, `indegree_eq_card_of_forall_iff`, `outdegree_eq_card_of_forall_iff`); a tree
  has no loop (`IsTree.source_ne_target`; lean4-banos2019, lean4-allman2023).
- `Phylogenetics/Hierarchy/Basic.lean`: compatibility of two sets of taxa (`Compatible`, `Compatible.symm`,
  `Compatible.compl_left`, `Compatible.compl_right`, `compatible_comm`), which was `NJ.Compat`, and of which
  lean4-nanuq (`GT.Compat`), lean4-phylo-tree-of-blobs, lean4-astral-ii, lean4-aster, lean4-astral-multi and
  lean4-depp have copies; `childClusters_eq_pair`, which was `NJ.childClusters_eq_pair` (lean4-wastral's
  `childClusters_eq_pair_of_laminar`, lean4-astral-ii's `childClusters_union`); `childClusters_eq_of_forall`
  (lean4-astral's `childClusters_eq_of_subset`); the symmetries of `geneTreeDisplays`
  (`geneTreeDisplays_swap_left`, `geneTreeDisplays_swap_right`, `geneTreeDisplays_swap_pairs`).
- `Phylogenetics/Hierarchy/Quartets.lean`: `SpeciesTree.isBinaryTree_unroot` (lean4-wastral,
  `Wastral/Length/MSCTimes/Remark1.lean`; lean4-caster's `search_isBinaryTree_unroot`).
- `Phylogenetics/Tree/Defs.lean`: splits (`IsSplit`, `Split`; lean4-nanuq's `IsSplit` and `Split`, lean4-astral's
  `IsBipartition`).
- `Phylogenetics/Tree/Splits.lean`: `QuartetTree.taxa_eq_union` (lean4-qmc's `taxa_eq_of_val`, lean4-wastral),
  `QuartetTree.taxa_eq_univ` (lean4-wastral, lean4-banos2019, lean4-phylo-network, lean4-ectoblob); the three
  quartet trees on four taxa (`quartetTree_three_ne`, `treesOn_eq_three`; lean4-wastral, lean4-caster,
  lean4-allman2023, lean4-banos2019); `card_bipartitionQuartets` (lean4-qmc, lean4-tob-qmc);
  `displays_unroot_iff`, `quartetSupport_unroot` (lean4-wastral, `Wastral/Algorithm/DP.lean`; lean4-astral-pro2,
  lean4-astral), from which `NMSC.displays_unroot_iff` is proved; `displays_eq_of_nested_or_disjoint`
  (lean4-wastral, `Wastral/Algorithm/NaivePlacement.lean`; lean4-caster's `cons_displays_unique`);
  `IsBinaryTree.existsUnique_displays` (lean4-aster, `Aster/Framework/Objective.lean`, under its name;
  lean4-caster); `IsBinaryTree.card_displays_eq_choose`, a binary tree on `n` taxa displays `n choose 4`
  quartet trees (lean4-astral-ii, lean4-astral-multi); `IsBinaryTree.eq_of_forall_displays` (lean4-astral,
  `Astral/Approach/Theorem1.lean`); `IsBinaryTree.isBinaryHierarchy_rootedAt` (lean4-astral-pro2,
  lean4-wastral, lean4-ectoblob, lean4-astral-pro); `isSplit_pair`, `IsSplit.eq_pair_of_mem`,
  `IsSplit.compl_mem`, `IsSplit.nonempty_of_mem`, `IsSplit.card_eq_two`, `IsUnrootedTree.isSplit_pair`.
- `Phylogenetics/Tree/AstralDP.lean`: the steps of the program on binary cluster trees
  (`IsBinaryClusterTree.childClusters_insert_left`, `childClusters_insert_right`, `childClusters_node`,
  `ssubset_union_left`, `ssubset_union_right`), which lean4-astral-multi and lean4-astral-pro copy;
  `IsBinaryClusterTree.mono` (lean4-astral's `isBinaryClusterTree_mono`), `IsSplitBy.cover` (lean4-astral),
  `IsSplitBy.taxa_subset` (lean4-wastral, lean4-astral-pro2); `IsBinaryClusterTree.exists_card_inter_eq_two`
  and `IsBinaryClusterTree.exists_displays` (lean4-wastral, `Wastral/Algorithm/NaivePlacement.lean`;
  lean4-caster). The recursion over allowed clusters for any weight `W` of tripartitions: `clusterValue`,
  `clusterValue_of_card_eq_one`, `clusterValue_of_card_ne_one` and `astralValue_eq_clusterValue` from
  lean4-astral-iii (`AstralIII/Notation.lean`: `recValue`, `astralValue_eq_recValue`); `clusterOptimalSplits`,
  `IsClusterTraceback`, `clusterNodeWeight`, `clusterTreeWeight`, `clusterValue_spec`,
  `isClusterTraceback_of_eq`, `exists_isClusterTraceback`, `IsClusterTraceback.spec`,
  `IsBinaryClusterTree.coe_clusterTreeWeight_le`, `IsBinaryClusterTree.clusterTreeWeight_node`,
  `clusterTreeWeight_leaf`, `clusterNodeWeight_pair`, `clusterNodeWeight_congr` from lean4-astral-pro
  (`AstralPro/Algorithm/DP.lean`: `dpValue`, `dpOptimalSplits`, `IsDPTraceback`, `dpNodeWeight`,
  `dpTreeWeight`, `dpValue_spec`, and its private `dp_*` lemmas). `astralValue` keeps its definition.
- `Phylogenetics/Tree/GeneTree/Basic.lean`: `GeneTree.disjoint_leafSet` (lean4-wastral,
  `Wastral/Algorithm/GeneTreeClusters.lean`; lean4-astral-ii).
- `Phylogenetics/Network/`: `RootedNetwork.IsPhylogenetic.not_reaches_target_source`; `reaches_split` and
  `avoiding_split` (lean4-allman2023, `Allman2023/LargeNetworks/CutOrder.lean`; lean4-ectoblob);
  `IsBelow.of_above` (lean4-phylo-network, `PhyloNetwork/External/HuberEtAl2025/Theorem51.lean`;
  lean4-allman2023's `isBelow_of_above`, lean4-ectoblob's `isBelow_of_reaches`); `IsBelow.reaches_or_reaches`,
  the order of two arcs with only the lower one below the taxon (lean4-allman2023's
  `order_of_isBelow_of_dominates`), of which `Dominates.reaches_or_reaches` is a case;
  `IsPhylogenetic.source_ne_target`; the degrees of binary networks (`outdegree_le_two_of_isBinary`,
  `indegree_le_two_of_isBinary`, `ne_root_of_two_le_indegree`; lean4-phylo-network, lean4-ectoblob,
  lean4-banos2019, lean4-snaq); `eq_of_leaf_reaches` (lean4-allman2023, lean4-banos2019);
  `RootedNetwork.SplitOffAt.mono` (lean4-allman2023, under the same name); `reaches_of_suppress_reaches`
  and `suppress_reaches_iff` (lean4-allman2023, lean4-banos2019); the steps of a semidirected network
  (`SemidirectedNetwork.SDStep`, `SDStep.joins`; lean4-banos2019's `SDStep`, lean4-nanuq's `SStep`) and the
  vertices and arcs of `semidirected hN hB hX` in the network (`source_rootTreeArc`,
  `semidirected_leaf_val`, `semidirected_target_val`, `semidirected_source_val_of_ne`,
  `semidirected_source_of_eq`, `semidirected_source_val_of_eq`; lean4-nanuq, lean4-allman2023).
  `RootedNetwork.IsPhylogenetic.target_ne_root` is in `Phylogenetics.Network.Basic`, with the same statement.
- `Phylogenetics/NMSC/DisplayedTreeModel.lean`: `RootedNetwork.displayedCluster_root` (lean4-ectoblob,
  lean4-nanuq).
- `Phylogenetics/NMSC/Exchangeability.lean`: `NMSC.cherryMass_alternatives_at`, the private
  `cut_alternatives_aux` of 0.8.0, under the name of lean4-allman2023 (`Allman2023/FourTaxa/Theorem1a.lean`),
  and `NMSC.nmscCF_alternatives_at`, from the same file.
- `Phylogenetics/NMSC/Level1/`: the quartet concordance factor as a sum over the subnetworks below a
  context (`quartetCF_eq_sum_subnet`, `exists_context_kernel`; lean4-camus,
  `Camus/External/NMSC/Context.lean`, in the namespace `External.NMSC`), of which `quartetCF_eq_sum_top`
  is a case; the concordance factors of a cycle from those of its components (`quartetCF_eq_of_components`;
  lean4-camus, `Camus/External/NMSC/Cycle.lean`), which `nmsc_quartetCF` uses; the expected score
  (`expectedScore`, the private `na_ES` of 0.8.0; lean4-camus's `expectedScore`, lean4-snaq's `escore`); the
  edges of the two sides of a cycle (`Net.Cycle.sideEdges`, the private `ncE` of 0.8.0, lean4-snaq's name);
  subnetworks (`Net.self_mem_subnets`, `Net.subnets_sublist_of_mem`, `Side.subnets_sublist_of_mem`,
  `Net.mem_subnets_trans`, `Side.mem_subnets_trans`, `Side.mem_subnets_of_mem_nodes`; lean4-snaq,
  `Snaq/Components/Cover.lean`, and lean4-camus); `forestBelow_empty`, `forestBelow_self` (lean4-snaq,
  lean4-banos2019, lean4-camus); `roots_pair` (lean4-allman2023, `Allman2023/FourTaxa/KernelBounds.lean`;
  lean4-snaq); `forestUnion_add_right`, `forestUnion_smul_right`, `le_forestUnion` (lean4-snaq,
  `Snaq/Components/Top.lean`, `Snaq/Identifiability/Positivity.lean`; lean4-camus);
  `Net.forestDist_vecMul_single`, the law of a single sampled lineage (lean4-snaq, `Snaq/Components/TypeOne.lean`;
  lean4-camus); `Net.pushRestrict_forestDist` and `Net.isGoodForest_of_forestDist_ne_zero`, the public forms
  of the private `nr_net` and `nr_supp_net`; `lineages_sampledAt`, once; `exp_neg_pathLen_add` (lean4-snaq,
  `Snaq/Identifiability/Closed.lean`, `exp_pathLen_trans`); and the other private steps of the table below.
- `Phylogenetics/MSC/MultiSample.lean`: the extended species tree for any number of lineages per taxon
  (`SpeciesTree.rootedDist_eq_rootedDist_extend`, `SpeciesTree.unrootedDist_extend`), from lean4-astral-multi
  (`AstralMulti/External/Allman2011/Extend.lean`, `External.Allman2011.rootedDist_extend` and
  `unrootedDist_extend`). `SpeciesTree.rootedDist_extend` keeps its statement, with at most two lineages per
  taxon, and is proved from the first.
- `Phylogenetics/MSC/Small.lean`: `mem_treeOfClusters_singleton_iff` and `treeOfClusters_compl`
  (lean4-banos2019, `Banos2019/External/AllmanDegnanRhodes2011/Quartets.lean`; lean4-astral,
  `Astral/External/Degnan2013/FourTaxa.lean`).
- `Phylogenetics/Coalescent/Times/`: `sum_range_const_div`, which was private (lean4-wastral,
  `Wastral/Length/MSCTimes/Kingman.lean`); `ForestObs.measurable_merge` (lean4-caster, `Caster/Hudson/Kingman.lean`,
  `hudson_measurable_merge`); `mem_lineagePairs_iff` (lean4-caster, `Caster/Hudson/AtomRoot.lean`).

### Private declarations of 0.8.0 that are public

| Private in 0.8.0 | Public in 0.9.0 |
| --- | --- |
| `np_exists_card_two`, `np_exists_card_two_of_three` | `IsGoodForest.exists_card_two`, `IsGoodForest.exists_card_two_of_three` |
| `np_sf`, `na_sing`, `na_roots_sing`, `na_card_mem_sing` | `singletonsOf`, `roots_singletonsOf`, `card_eq_one_of_mem_singletonsOf` |
| `np_forestBelow_empty` | `forestBelow_empty` |
| `np_GoodSupp`, `np_goodSupp_single`, `np_goodSupp_vecMul`, `np_goodSupp_forestUnion`, `np_goodSupp_cycle` | `GoodSupport`, `goodSupport_single`, `goodSupport_vecMul`, `goodSupport_forestUnion`, `goodSupport_cycle` |
| `np_lineages_forestBelow_subset`, `np_sum_vecMul`, `np_sum_forestUnion`, `np_sum_powerset_weights`, `np_vecMul_relabel` | `lineages_forestBelow_subset`, `sum_vecMul_kingmanTransition`, `sum_forestUnion`, `sum_powerset_pow_mul_pow_sdiff`, `vecMul_relabelFamily` |
| `ns_splitScore`, `ns_quartetScore_eq`, `ns_splitScore_compl`, `ns_splitScore_of_two`, `ns_splitScore_sum` | `splitScore`, `quartetScore_eq_splitScore`, `splitScore_compl`, `splitScore_of_two`, `splitScore_sum` |
| `ns_card_compl_two`, `ns_laminar_two` | `card_compl_of_card_eq_two`, `eq_or_eq_compl_of_card_eq_two` |
| `na_arm`, `na_eL`, `na_eR`, `na_leftArm_eq`, `na_rightArm_eq` | `armByHeight`, `leftArmLength`, `rightArmLength`, `leftArm_eq_armByHeight`, `rightArm_eq_armByHeight` |
| `na_single_vecMul_apply` | `single_one_vecMul_apply` |
| `na_ES`, `na_ES_add`, `na_ES_smul`, `na_ES_single`, `na_ES_nice` | `expectedScore`, `expectedScore_add`, `expectedScore_smul`, `expectedScore_single`, `NiceKernel.expectedScore_single_vecMul` |
| `na_pairScore`, `na_pairScore_compl`, `na_score_sing`, `na_merged_good`, `na_score_merged` | `pairScore`, `pairScore_compl`, `quartetScore_of_forall_card_eq_one`, `isGoodForest_insert_pair`, `quartetScore_insert_pair_union` |
| `ns_net_congr`, `ns_side_congr`, `ns_net_indep`, `ns_side_indep` | `Net.forestDistOf_congr`, `Side.forestDistOf_congr`, `Net.forestDistOf_elim_of_count_eq_zero`, `Side.forestDistOf_elim_of_count_eq_zero` |
| `ns_forestUnion_vecMul_left`, `ns_forestUnion_vecMul_right`, `ns_cycle_linear` | `forestUnion_vecMul_left`, `forestUnion_vecMul_right`, `sum_powerset_mul_vecMul` |
| `ns_net_linear`, `ns_side_linear`, `ns_net_bind_some`, `ns_side_bind_some` | `Net.exists_forestDistOf_elim_eq_vecMul`, `Side.exists_forestDistOf_elim_eq_vecMul`, `Net.bind_some_bind`, `Side.bind_some_bind` |
| `ns_net_context`, `ns_side_context`, `ns_context_nodup`, `ns_context_cover`, `ns_context_nice` | `Net.exists_context`, `Side.exists_context`, `Net.context_nodup`, `Net.context_cover`, `Net.niceKernel_context` |
| `ns_single_relabel`, `ns_lineages_sampledAt` | `single_one_relabelFamily_symm_apply`, `lineages_sampledAt` |
| `ncE`, `ncE_length`, `ncE_zero`, `ncE_side₁`, `ncE_side₂`, `ncE_last`, `ncE_p`, `ncE_p1` | `Net.Cycle.sideEdges`, `length_sideEdges`, `sideEdges_getD_zero`, `sideEdges_getD_side₁`, `sideEdges_getD_side₂`, `sideEdges_getD_last`, `sideEdges_getD_length_side₁`, `sideEdges_getD_length_side₁_add_one` |
| `nc_edges_of_ne`, `nc_edges_of_eq`, `nc_edgeLen_of_ne`, `nc_edgeLen_of_lt`, `nc_edgeLen_of_eq_p`, `nc_edgeLen_of_eq_of_gt` | `Net.Cycle.edges_of_top_ne`, `edges_of_top_eq`, `edgeLen_of_top_ne`, `edgeLen_of_lt`, `edgeLen_length_side₁_of_top_eq`, `edgeLen_of_top_eq_of_gt` |
| `nc_components_of_eq`, `nc_components_of_ne`, `nc_component_of_le`, `nc_components_pairwise` | `Net.Cycle.components_of_top_eq`, `components_of_top_ne`, `component_of_size_le`, `pairwise_disjoint_components` |
| `nc_top_leaves`, `nc_top_sublist`, `nc_below_sublist`, `nc_pendant₁_sublist`, `nc_pendant₂_sublist` | `Net.Cycle.leaves_top`, `leaves_top_sublist`, `leaves_below_sublist`, `leaves_sublist_of_mem_side₁`, `leaves_sublist_of_mem_side₂` |
| `ncT`, `ncT_perm`, `ncT_taxa_subset`, `ncT_pairwise` | `Net.Cycle.hangingNets`, `hangingNets_leaves_perm`, `taxa_subset_of_mem_hangingNets`, `pairwise_disjoint_hangingNets` |
| `nc_top_taxa_subset`, `nc_component_subset_top`, `nc_component_subset` | `Net.Cycle.top_taxa_subset`, `component_subset_top`, `component_subset` |
| `nc_pendant_dist`, `nc_side₁_eq_leftArm`, `nc_side₂_eq_rightArm`, `nc_rv`, `nc_sum_top` | `Net.Cycle.forestDist_vecMul_of_component_eq`, `forestDist_side₁_eq_leftArm`, `forestDist_side₂_eq_rightArm`, `exists_displayed_shape`, `sum_top_forestDist_mul_quartetScore` |
| `nc_side_isMetric_nodes`, `nc_pendant_sublist`, `ncTopLen`, `ncTopLen_of_nil`, `ncTopLen_of_pos` | `Side.IsMetric.lengths_pos`, `Side.leaves_sublist_of_mem_nodes`, `Side.topLen`, `Side.topLen_of_nodes_eq_nil`, `Side.topLen_of_pos` |
| `nc_card_filter_le_one`, `nc_card_roots_posForest`, `nc_single_posForest`, `nc_posForest_cases`, `nc_posForest_congr`, `nc_pathCF_congr` | `card_filter_eq_le_one_of_injective`, `card_roots_posForest_le_one`, `single_posForest_vecMul_kingmanTransition`, `posForest_eq_empty_or_singleton`, `posForest_congr`, `pathCF_congr` |
| `nr_push`, `nr_push_kT` | `pushRestrict`, `pushRestrict_vecMul_kingmanTransition` |
| `mb_toRightEnd_ne`, `mb_toRightEnd_le` | `toRightEnd_ne`, `toRightEnd_le` |
| `NMSC.cut_alternatives_aux` | `NMSC.cherryMass_alternatives_at` |
| `childClusters_eq_of_forall` (in `Tree/AstralDP.lean`) | `childClusters_eq_of_forall` (in `Hierarchy/Basic.lean`) |
| `IsBinaryClusterTree.childClusters_insert_left`, `childClusters_insert_right`, `childClusters_node` | the same names |
| `IsBinaryClusterTree.ssubset_union_left_of` | `IsBinaryClusterTree.ssubset_union_left`, `IsBinaryClusterTree.ssubset_union_right` |
| `IsHierarchy.exists_eq_pair_of_mem` | `Finset.exists_eq_pair_of_mem` |
| `nd_injective` | `Matrix.injective_vecFour` |
| `sum_range_const_div`, `List.sum_map_eq_sum_range` | the same names |

The private `hier_compat_compl` and `steel_compl_mem_unroot` are `Compatible.compl_left` and `compl_mem_unroot`.

### Deprecated names

Each of these is an alias of the name after it, with `@[deprecated (since := "2026-12-14")]`, in the module of
0.8.0.

| Deprecated | Use |
| --- | --- |
| `ne_of_card_four` | `Finset.ne_of_card_four` |
| `TreeMetric.card_four_of_ne` | `Finset.card_four_of_ne` |
| `rl_mem_iff_of_subtype_eq` | `Finset.mem_iff_of_subtype_eq` |
| `SplitsEquivalence.reachable_deleteEdges_or` | `SimpleGraph.Connected.reachable_or_reachable_deleteEdges` |
| `SplitsEquivalence.exists_adj_reachable_deleteEdges` | `SimpleGraph.Connected.exists_adj_reachable_deleteEdges` |
| `SplitsEquivalence.reachable_deleteEdges_iso` | `SimpleGraph.reachable_deleteEdges_singleton_iso` |
| `NJ.Compat` | `Compatible` |
| `NJ.Compat.symm`, `NJ.Compat.compl_right`, `NJ.Compat.compl_left` | `Compatible.symm`, `Compatible.compl_right`, `Compatible.compl_left` |
| `NJ.childClusters_eq_pair` | `childClusters_eq_pair` |
| `NMSC.target_ne_root`, `RootedNetwork.target_ne_root_of_isPhylogenetic` | `RootedNetwork.IsPhylogenetic.target_ne_root` |
| `NMSC.source_ne_target` | `RootedNetwork.IsPhylogenetic.source_ne_target` |

`NJ.Compat` is a definition: its alias is another constant, so `Compatible`'s lemmas do not apply to it by
`rw` or `simp`. The statements of neighbor joining and of the four-point theorem that mentioned it state
`Compatible` (`NJ.Inv`, `NJ.Nbr.compat_union`, `NJ.nbr_iff_compat`, `NJ.compat_of_inside`,
`FourPoint.IsModel`, `FourPoint.sideWeight_eq_zero` and the other uses), the same proposition.

### Statements

- `NMSC.allocationWeight_const_eq_one` holds without `[Nonempty R]`, as in lean4-phylo-network.
- `NMSC.downClosed_erase_root`, `NMSC.root_notMem_belowSet`, `NMSC.belowSet_subset_erase`,
  `NMSC.root_notMem_strictBelow` and `NMSC.strictBelow_subset_erase` drop an unused `[Fintype E]`.
- `quartetCF_eq_sum_top`, `nmsc_quartetCF`, `SpeciesTree.rootedDist_extend`, `NMSC.displays_unroot_iff`,
  `compatible_symm`, `kingmanTransition_add`, `kingmanTransition_nonneg`, `Dominates.reaches_or_reaches` and
  `DirectedMultigraph.isAcyclic_of_rank` keep their statements and are proved from the general results above.

The areas `Graphs` and `Trees` of `scripts/layers.toml` import `ForMathlib`, and the new area `Models` imports
`ForMathlib` and `Trees`.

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
