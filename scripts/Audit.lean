module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library, so that the proofs are visible to the axiom
-- check (the module system hides them from a plain `import`). Generate the lines with
--   (echo Phylogenetics.lean; find Phylogenetics -name '*.lean') | sort | sed 's/\.lean$//; s#/#.#g; s/^/import all /'
import all Phylogenetics
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree

/-!
# Axiom audit of the library `Phylogenetics`

`lake env lean scripts/Audit.lean` (in `Phylogenetics/`, or `lake env lean Phylogenetics/scripts/Audit.lean` from
a project that requires `Phylogenetics`) checks that every declaration of the library, private and
auxiliary ones included, depends only on Lean's standard axioms `propext`, `Classical.choice` and
`Quot.sound` (a `sorry` would show up as the axiom `sorryAx`), and lists the axioms of its main
theorems. Declarations of the library in Mathlib's namespaces are covered too: the check goes through
modules, not namespaces.
-/

open Lean Elab Command

namespace PhyloAudit

/-- The main theorems of the library, with a short label. -/
meta def mainResults : List (String × Name) :=
  [("Tavaré's formula for the number of lineages", ``Phylogenetics.deathProb_eq_tavare),
   ("Marginalization of the multispecies coalescent", ``Phylogenetics.SpeciesTree.rootedDist_restrict),
   ("Several lineages per taxon are one lineage per leaf of the extended species tree",
    ``Phylogenetics.SpeciesTree.rootedDist_eq_rootedDist_extend),
   ("Kingman's coalescent with times is consistent under sampling",
    ``Phylogenetics.popLaw_map_restrictLineages_popRun),
   ("Marginalization of the multispecies coalescent with times",
    ``Phylogenetics.SpeciesTree.IsInducedAlong.identDistrib_profile),
   ("Marginalization of the multispecies coalescent with times to a set of taxa",
    ``Phylogenetics.SpeciesTree.identDistrib_profile_restrict),
   ("The multispecies coalescent with times has the gene tree topologies of rootedDist",
    ``Phylogenetics.SpeciesTree.mscSourcesLaw_clusters_mscGeneTree),
   ("Unrooted trees are determined by their quartets", ``Phylogenetics.mem_unroot_iff_quartets),
   ("NMSC quartet CFs of the components of a cycle", ``Phylogenetics.nmsc_quartetCF),
   ("Sampling consistency: CFs of gene trees on all the taxa", ``Phylogenetics.quartetCF_eq_displays),
   ("Every metric cycle is the cycle of a network", ``Phylogenetics.MetricCycle.exists_net_nmscQuartetCF),
   ("Networks as directed graphs", ``Phylogenetics.MetricDigraph.isNetwork_iff_exists_net),
   ("One hybrid node per cycle", ``Phylogenetics.MetricDigraph.IsNetwork.existsUnique_isHybrid),
   ("Anchor nodes of a quartet", ``Phylogenetics.GeneTree.countP_isAnchor),
   ("The NMSC is a probability distribution on gene trees", ``Phylogenetics.Net.sum_geneTreeDist),
   ("The gene trees of the NMSC are hierarchies", ``Phylogenetics.geneTreeDist_isHierarchy),
   ("Contracting the blobs of a connected graph gives a tree",
    ``Phylogenetics.DirectedMultigraph.bridgeQuotient_isTree),
   ("The tree of blobs is an unrooted tree", ``Phylogenetics.RootedNetwork.isUnrootedTree_treeOfBlobs),
   ("Cut splits on a set of taxa are those of the induced network",
    ``Phylogenetics.RootedNetwork.hasCutSplitOn_iff_inducedNetwork_hasCutSplit),
   ("A level-1 digraph is a phylogenetic rooted network",
    ``Phylogenetics.MetricDigraph.toRootedNetwork_isPhylogenetic),
   ("Unrooted trees are the compatible split families", ``Phylogenetics.isUnrootedTree_iff),
   ("A binary tree on n taxa displays n choose 4 quartet trees",
    ``Phylogenetics.IsBinaryTree.card_displays_eq_choose),
   ("A tree metric determines the tree and the weights",
    ``Phylogenetics.TreeMetric.eq_of_treeMetric_eq),
   ("The general NMSC is a probability distribution on gene trees", ``Phylogenetics.sum_geneTreeDist),
   ("Sampling consistency of the general NMSC", ``Phylogenetics.NMSC.sum_injDist_trace),
   ("Exchangeability across a cut edge", ``Phylogenetics.NMSC.exchangeability),
   ("The split of a fork has the largest concordance factor", ``Phylogenetics.NMSC.nmscCF_lt_of_fork),
   ("Concordance factors are entire in the parameters",
    ``Phylogenetics.analyticOnNhd_nmscCF_coordMetric),
   ("Concordance factors that differ at some parameters differ at generic parameters",
    ``Phylogenetics.RootedNetwork.isGenericNull_nmscCF_eq),
   ("The zero set of a real analytic function that is not identically zero is null",
    ``AnalyticOnNhd.prod_pi_volume_setOf_eq_zero),
   ("The term-based coalescent is the general one at correlation 0",
    ``Phylogenetics.Net.geneTreeDist_toRootedNetwork),
   ("The multispecies coalescent is the general one on a tree",
    ``Phylogenetics.SpeciesTree.rootedDist_eq_geneTreeDist),
   ("Concordance factors of the induced network", ``Phylogenetics.NMSC.nmscCF_inducedNetwork),
   ("Neighbor joining is exact on tree metrics", ``Phylogenetics.NJ.isExactBuilder_nj),
   ("Buneman's four-point theorem", ``Phylogenetics.FourPoint.isFourPoint_iff),
   ("The optimum of the ASTRAL dynamic program", ``Phylogenetics.astralTree_isAstralOptimal),
   ("The recursion over allowed clusters for any weight of tripartitions",
    ``Phylogenetics.clusterValue_spec),
   ("A nearest neighbor interchange keeps a tree binary", ``Phylogenetics.IsBinaryTree.nni),
   ("At rho = 1, the mixture over the displayed trees", ``Phylogenetics.RootedNetwork.nmscCF_rho_one),
   ("At rho = 1, a bound on concordance factors from an arc separating a cherry",
    ``Phylogenetics.RootedNetwork.one_sub_exp_le_sub_nmscCF_rho_one),
   ("Binary digraphs with edge-disjoint cycles are level-1 in their blobs",
    ``Phylogenetics.MetricDigraph.isLevelOne_ofBinary),
   ("The law of a site pattern on the tree induced on a set of leaves",
    ``Phylogenetics.treePatternProb_marginal),
   ("On four taxa, the law of a site pattern does not depend on the root (the pulley principle)",
    ``Phylogenetics.treePatternProb_quartet)]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_phylo" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut rows : Array String := #["| Result | Lean | Axioms |", "| --- | --- | --- |"]
  for (label, n) in mainResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    rows := rows.push s!"| {label} | `{n}` | {", ".intercalate (axs.toList.map toString)} |"
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`Phylogenetics).isPrefixOf m then
      for c in d.constNames do
        count := count + 1
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {count} declarations of Phylogenetics: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end PhyloAudit

#audit_phylo
