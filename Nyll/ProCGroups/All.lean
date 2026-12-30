/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InducedFunctions.All
public import Nyll.ProCGroups.InducedSemidirect
public import Nyll.ProCGroups.Abelian.All
public import Nyll.ProCGroups.Abelian.DenseFibre
public import Nyll.ProCGroups.Boundary.All
public import Nyll.ProCGroups.Categorical.All
public import Nyll.ProCGroups.Cohomology.All
public import Nyll.ProCGroups.CompletedGroupAlgebra.All
public import Nyll.ProCGroups.Completion.All
public import Nyll.ProCGroups.CrowellExactSequence.All
public import Nyll.ProCGroups.DirectSystems.All
public import Nyll.ProCGroups.Duality
public import Nyll.ProCGroups.FiniteGeneration.All
public import Nyll.ProCGroups.FiniteGroups.All
public import Nyll.ProCGroups.FiniteGroups.ConjugacyClasses
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.All
public import Nyll.ProCGroups.FoxDifferential.All
public import Nyll.ProCGroups.Frattini
public import Nyll.ProCGroups.FreeConstructions.All
public import Nyll.ProCGroups.FreeProC.All
public import Nyll.ProCGroups.FreeProducts.All
public import Nyll.ProCGroups.Generation.All
public import Nyll.ProCGroups.GolodShafarevich.All
public import Nyll.ProCGroups.GroupTheory.All
public import Nyll.ProCGroups.InverseSystems.All
public import Nyll.ProCGroups.LocalWeight.All
public import Nyll.ProCGroups.NormalSubgroups.All
public import Nyll.ProCGroups.Order.All
public import Nyll.ProCGroups.Presentations.All
public import Nyll.ProCGroups.ProC.All
public import Nyll.ProCGroups.ProP.All
public import Nyll.ProCGroups.Profinite.All
public import Nyll.ProCGroups.ReidemeisterSchreier.All
public import Nyll.ProCGroups.TopologicalGroups
public import Nyll.ProCGroups.Topologies.All
public import Nyll.ProCGroups.WreathProducts


public import Nyll.ProCGroups.InducedFunctions
public import Nyll.ProCGroups.StrongCompleteness.All
public import Nyll.ProCGroups.Abelian.ClosedTests
public import Nyll.ProCGroups.Abelian.ComponentLift
public import Nyll.ProCGroups.Abelian.ComponentQuotient
public import Nyll.ProCGroups.Abelian.DegreeDiscreteQuotient
public import Nyll.ProCGroups.Abelian.DegreeEmbedding
public import Nyll.ProCGroups.Abelian.DirectSumBox
public import Nyll.ProCGroups.Abelian.DirectSumQuotient
public import Nyll.ProCGroups.Abelian.FiniteImageBound
public import Nyll.ProCGroups.Abelian.FiniteTestExtension
public import Nyll.ProCGroups.Abelian.IntegerCharacters
public import Nyll.ProCGroups.Abelian.OpenRange
public import Nyll.ProCGroups.Abelian.PrimaryDiscrete
public import Nyll.ProCGroups.Abelian.PrimaryExponent
public import Nyll.ProCGroups.Abelian.PrimaryOpen
public import Nyll.ProCGroups.Abelian.PrimarySeparation
public import Nyll.ProCGroups.Abelian.QuotientPresentation
public import Nyll.ProCGroups.Abelian.QuotientTransport
public import Nyll.ProCGroups.Abelian.TorsionDetection
public import Nyll.ProCGroups.Profinite.BoundedQuotients
public import Nyll.ProCGroups.Topologies.QuotientComparison
public import Nyll.ProCGroups.Abelian.DenseExtension
public import Nyll.ProCGroups.Topologies.RestrictedQuotient
public import Nyll.ProCGroups.Abelian.CompletionCorrespondence
public import Nyll.ProCGroups.Abelian.DenseCompletion
public import Nyll.ProCGroups.Abelian.OpenDenseComparison
public import Nyll.ProCGroups.InverseSystems.AdditiveQuotients
public import Nyll.ProCGroups.InverseSystems.AdditiveKernelEquivalence
public import Nyll.ProCGroups.InverseSystems.AdditiveStageEquivalences
public import Nyll.ProCGroups.InverseSystems.AdditiveStageMaps

/-!
# Profinite and pro-C groups

Profinite and pro-C groups, finite quotients, inverse limits, free products and presentations.
Includes completed group algebras, Fox differentials and relation-theoretic constructions.
-/
