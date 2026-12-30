/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Abelianization
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.FreeProC.CanonicalData
public import Nyll.ProCGroups.FreeProC.Characterization.All
public import Nyll.ProCGroups.FreeProC.Criteria.All
public import Nyll.ProCGroups.FreeProC.FiniteBasis
public import Nyll.ProCGroups.FreeProC.FreeBasisComparison
public import Nyll.ProCGroups.FreeProC.FreeMetabelianOuterTopology
public import Nyll.ProCGroups.FreeProC.FreeProPBasisAcrossUniverses
public import Nyll.ProCGroups.FreeProC.FiniteRankSourceData
public import Nyll.ProCGroups.FreeProC.FinitelyGenerated
public import Nyll.ProCGroups.FreeProC.SolvableQuotients
public import Nyll.ProCGroups.FreeProC.Universe
public import Nyll.ProCGroups.FreeProC.Construction
public import Nyll.ProCGroups.FreeProC.ActualFreeProPAbelianCoordinates
public import Nyll.ProCGroups.FreeProC.MetabelianMatrixAction
public import Nyll.ProCGroups.FreeProC.MetabelianClosedSubgroupAction
public import Nyll.ProCGroups.FreeProC.PadicAbelianization
public import Nyll.ProCGroups.FreeProC.ProPChosenCoordinateInjectivity
public import Nyll.ProCGroups.FreeProC.ProPChosenGenerators
public import Nyll.ProCGroups.FreeProC.ProPConverseSchreier
public import Nyll.ProCGroups.FreeProC.ProPPrimitiveBasis
public import Nyll.ProCGroups.FreeProC.ProPPrimitiveSourceTransport
public import Nyll.ProCGroups.FreeProC.ProfiniteNielsenShears
public import Nyll.ProCGroups.FreeProC.CyclicAbelianCoordinates
public import Nyll.ProCGroups.FreeProC.DerivedCyclicCoordinates
public import Nyll.ProCGroups.FreeProC.FreeMetabelianFromAbelianCoverCharacters
public import Nyll.ProCGroups.FreeProC.FreeOpenSubgroupCharacterCardinality
public import Nyll.ProCGroups.FreeProC.FreeProfiniteMetabelianUnitPowers
public import Nyll.ProCGroups.FreeProC.FreeProfiniteRankTwoMatrixLifts
public import Nyll.ProCGroups.FreeProC.MarkedFreeProfiniteSurjection
public import Nyll.ProCGroups.FreeProC.PeripheralNormalGenerator
public import Nyll.ProCGroups.FreeProC.ProfiniteAbelianCoordinates
public import Nyll.ProCGroups.FreeProC.ProfiniteBasisPowers
public import Nyll.ProCGroups.FreeProC.RankTwoMaxSolvPeripheral
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianCenter
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianCoverMarking
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianDerivedBasis
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianNormalGenerator
public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianPeripheral
public import Nyll.ProCGroups.FreeProC.Converging.All
public import Nyll.ProCGroups.FreeProC.Examples.All
public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.All
public import Nyll.ProCGroups.FreeProC.Lifting.All
public import Nyll.ProCGroups.FreeProC.Multiplicity.All
public import Nyll.ProCGroups.FreeProC.PerfectKernel.All
public import Nyll.ProCGroups.FreeProC.Pointed.All
public import Nyll.ProCGroups.FreeProC.PointedRank.All
public import Nyll.ProCGroups.FreeProC.RankCriteria.All
public import Nyll.ProCGroups.FreeProC.Residual.All
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.All
public import Nyll.ProCGroups.FreeProC.Subdirect.All
public import Nyll.ProCGroups.FreeProC.WeakLifting.All
public import Nyll.ProCGroups.FreeProC.Cardinalities.All
public import Nyll.ProCGroups.FreeProC.InvariantBases.All
public import Nyll.ProCGroups.FreeProC.InverseLimits.All

/-!
# Free pro-`C` groups

This aggregate module exposes the construction and universal property of free pro-`C` groups,
finite-basis and finite-generation results, canonical source data, characterizations, and
applications to abelian and solvable quotients. It includes pointed and converging bases,
residual quotients, and freeness criteria via finite embedding problems.
-/
