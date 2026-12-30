/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Basic
public import Nyll.ProCGroups.Profinite.OpenSubgroups

public import Nyll.ProCGroups.Profinite.CentralLifts


public import Nyll.ProCGroups.Profinite.CompatibleSubgroupImages
public import Nyll.ProCGroups.Profinite.GaloisAction
public import Nyll.ProCGroups.Profinite.GaloisRealization
public import Nyll.ProCGroups.Profinite.Frattini
public import Nyll.ProCGroups.Profinite.FrattiniGeneration
public import Nyll.ProCGroups.Profinite.FrattiniLimits
public import Nyll.ProCGroups.Profinite.FrattiniCover
public import Nyll.ProCGroups.Profinite.FrattiniQuotient
public import Nyll.ProCGroups.Profinite.CofinalSubgroupSelection
public import Nyll.ProCGroups.Profinite.Conjugacy
public import Nyll.ProCGroups.Profinite.ElementaryAbelianComplements
public import Nyll.ProCGroups.Profinite.FiniteFrobeniusImages
public import Nyll.ProCGroups.Profinite.FiniteSubfields
public import Nyll.ProCGroups.Profinite.FixedPointFreeQuotients
public import Nyll.ProCGroups.Profinite.FrattiniArgument
public import Nyll.ProCGroups.Profinite.FrattiniBasis
public import Nyll.ProCGroups.Profinite.FrattiniHomomorphisms
public import Nyll.ProCGroups.Profinite.FrattiniIntersections
public import Nyll.ProCGroups.Profinite.FrattiniOpenness
public import Nyll.ProCGroups.Profinite.FrattiniPrimes
public import Nyll.ProCGroups.Profinite.FrattiniSeries
public import Nyll.ProCGroups.Profinite.FrattiniSubgroups
public import Nyll.ProCGroups.Profinite.Frobenius
public import Nyll.ProCGroups.Profinite.FrobeniusCommutators
public import Nyll.ProCGroups.Profinite.FrobeniusComplement
public import Nyll.ProCGroups.Profinite.FrobeniusGenerator
public import Nyll.ProCGroups.Profinite.FrobeniusKernel
public import Nyll.ProCGroups.Profinite.FrobeniusKernelUniqueness
public import Nyll.ProCGroups.Profinite.FrobeniusLimits
public import Nyll.ProCGroups.Profinite.FrobeniusNilpotency
public import Nyll.ProCGroups.Profinite.FrobeniusNormalSubgroups
public import Nyll.ProCGroups.Profinite.FrobeniusPresentation
public import Nyll.ProCGroups.Profinite.FrobeniusQuotientCriterion
public import Nyll.ProCGroups.Profinite.FrobeniusStabilization
public import Nyll.ProCGroups.Profinite.FrobeniusSylow
public import Nyll.ProCGroups.Profinite.Fusion
public import Nyll.ProCGroups.Profinite.FusionLimits
public import Nyll.ProCGroups.Profinite.Hall
public import Nyll.ProCGroups.Profinite.HallComplements
public import Nyll.ProCGroups.Profinite.HallIntersections
public import Nyll.ProCGroups.Profinite.HallLimits
public import Nyll.ProCGroups.Profinite.HallProducts
public import Nyll.ProCGroups.Profinite.HallQuotients
public import Nyll.ProCGroups.Profinite.HallRestriction
public import Nyll.ProCGroups.Profinite.HallSolvability
public import Nyll.ProCGroups.Profinite.HallSubgroups
public import Nyll.ProCGroups.Profinite.HallTransfer
public import Nyll.ProCGroups.Profinite.InvariantCosets
public import Nyll.ProCGroups.Profinite.IsolatedConjugacy
public import Nyll.ProCGroups.Profinite.IsolatedHall
public import Nyll.ProCGroups.Profinite.IsolatedQuotients
public import Nyll.ProCGroups.Profinite.LowerCentralSeries
public import Nyll.ProCGroups.Profinite.LowerPCentralBasis
public import Nyll.ProCGroups.Profinite.LowerPCentralCommutator
public import Nyll.ProCGroups.Profinite.LowerPCentralFactors
public import Nyll.ProCGroups.Profinite.LowerPCentralFinite
public import Nyll.ProCGroups.Profinite.LowerPCentralSeries
public import Nyll.ProCGroups.Profinite.MaximalSubgroups
public import Nyll.ProCGroups.Profinite.NormalHall
public import Nyll.ProCGroups.Profinite.PadicGeneralLinearSylow
public import Nyll.ProCGroups.Profinite.PrimePowerTower
public import Nyll.ProCGroups.Profinite.Pronilpotent
public import Nyll.ProCGroups.Profinite.PronilpotentSeparation
public import Nyll.ProCGroups.Profinite.ProsolvableHall
public import Nyll.ProCGroups.Profinite.ProsolvableKernel
public import Nyll.ProCGroups.Profinite.Prosupersolvable
public import Nyll.ProCGroups.Profinite.ProsupersolvableSylow
public import Nyll.ProCGroups.Profinite.SmallNormalQuotients
public import Nyll.ProCGroups.Profinite.SubgroupSelection
public import Nyll.ProCGroups.Profinite.Sylow
public import Nyll.ProCGroups.Profinite.SylowBasis
public import Nyll.ProCGroups.Profinite.SylowBasisConjugacy
public import Nyll.ProCGroups.Profinite.SylowConjugation
public import Nyll.ProCGroups.Profinite.SylowProduct
public import Nyll.ProCGroups.Profinite.SylowSpan

/-!
# Profinite groups

This aggregate module exposes separation and permanence results for profinite groups and their
open subgroups. It includes Hall and Sylow theory, Frattini quotients and covers,
Frobenius groups, and realization of profinite groups as Galois groups.
-/
