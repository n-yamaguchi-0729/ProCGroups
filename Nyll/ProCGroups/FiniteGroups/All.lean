/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AllFinite
public import Nyll.ProCGroups.FiniteGroups.Classes
public import Nyll.ProCGroups.FiniteGroups.EquivPermCompSuccAboveEqSuccAboveCompSignEq
public import Nyll.ProCGroups.FiniteGroups.InducedFunctions
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.FiniteGroups.PrimeOrderHom
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity
public import Nyll.ProCGroups.FiniteGroups.SigmaPowerDetection
public import Nyll.ProCGroups.FiniteGroups.Solvable
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.FiniteGroups.TupleSuccAboveSortCompSuccAboveEq


public import Nyll.ProCGroups.FiniteGroups.Actions.All
public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelian
public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelianCriterion
public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.ProCGroups.FiniteGroups.FaithfulAbelianExtension
public import Nyll.ProCGroups.FiniteGroups.GeneratingLifts
public import Nyll.ProCGroups.FiniteGroups.BinarySubdirectProducts
public import Nyll.ProCGroups.FiniteGroups.BurnsideClass
public import Nyll.ProCGroups.FiniteGroups.BurnsideSolvability
public import Nyll.ProCGroups.FiniteGroups.CentralCommutatorPowers
public import Nyll.ProCGroups.FiniteGroups.CharacterClassSum
public import Nyll.ProCGroups.FiniteGroups.CharacterDecomposition
public import Nyll.ProCGroups.FiniteGroups.CharacterInversion
public import Nyll.ProCGroups.FiniteGroups.CharacterOrthogonality
public import Nyll.ProCGroups.FiniteGroups.CharacterPairing
public import Nyll.ProCGroups.FiniteGroups.CharacterRecognition
public import Nyll.ProCGroups.FiniteGroups.CharacteristicPrimeSubgroup
public import Nyll.ProCGroups.FiniteGroups.ClassCounterexamples
public import Nyll.ProCGroups.FiniteGroups.ClassInduction
public import Nyll.ProCGroups.FiniteGroups.CompositionClasses
public import Nyll.ProCGroups.FiniteGroups.CompositionExamples
public import Nyll.ProCGroups.FiniteGroups.CompositionSeries
public import Nyll.ProCGroups.FiniteGroups.CompositionVarieties
public import Nyll.ProCGroups.FiniteGroups.ConjugateImages
public import Nyll.ProCGroups.FiniteGroups.CoprimeActions
public import Nyll.ProCGroups.FiniteGroups.CoprimeCharacter
public import Nyll.ProCGroups.FiniteGroups.CoprimeCocycles
public import Nyll.ProCGroups.FiniteGroups.CoprimeIndices
public import Nyll.ProCGroups.FiniteGroups.CyclicIndexTwo
public import Nyll.ProCGroups.FiniteGroups.CyclicOrQuaternion
public import Nyll.ProCGroups.FiniteGroups.CyclicSylowCriterion
public import Nyll.ProCGroups.FiniteGroups.ExactSequenceClosure
public import Nyll.ProCGroups.FiniteGroups.FactorsOfExtensions
public import Nyll.ProCGroups.FiniteGroups.FixedPointFreeNorm
public import Nyll.ProCGroups.FiniteGroups.FixedPointFreePGroup
public import Nyll.ProCGroups.FiniteGroups.FrattiniPrimes
public import Nyll.ProCGroups.FiniteGroups.FrobeniusAbelianAction
public import Nyll.ProCGroups.FiniteGroups.FrobeniusCharacter
public import Nyll.ProCGroups.FiniteGroups.FrobeniusCosets
public import Nyll.ProCGroups.FiniteGroups.FrobeniusExtension
public import Nyll.ProCGroups.FiniteGroups.FrobeniusInvolutions
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernel
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelCriterion
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelUniqueness
public import Nyll.ProCGroups.FiniteGroups.FrobeniusNormObstruction
public import Nyll.ProCGroups.FiniteGroups.FrobeniusNormalizer
public import Nyll.ProCGroups.FiniteGroups.FrobeniusPrimeSubgroups
public import Nyll.ProCGroups.FiniteGroups.FrobeniusQuotientComplement
public import Nyll.ProCGroups.FiniteGroups.FrobeniusQuotientSylow
public import Nyll.ProCGroups.FiniteGroups.GeneralLinearKernel
public import Nyll.ProCGroups.FiniteGroups.GeneralLinearReduction
public import Nyll.ProCGroups.FiniteGroups.GeneralLinearResidues
public import Nyll.ProCGroups.FiniteGroups.GeneralLinearSylow
public import Nyll.ProCGroups.FiniteGroups.Hall
public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Nyll.ProCGroups.FiniteGroups.HallIntersections
public import Nyll.ProCGroups.FiniteGroups.HallRestriction
public import Nyll.ProCGroups.FiniteGroups.HallSolvability
public import Nyll.ProCGroups.FiniteGroups.IntegralTrace
public import Nyll.ProCGroups.FiniteGroups.IsolatedHall
public import Nyll.ProCGroups.FiniteGroups.MaximalAbelianNormal
public import Nyll.ProCGroups.FiniteGroups.MelnikovClassification
public import Nyll.ProCGroups.FiniteGroups.NilpotentVariety
public import Nyll.ProCGroups.FiniteGroups.NormalHall
public import Nyll.ProCGroups.FiniteGroups.PermutingSubgroups
public import Nyll.ProCGroups.FiniteGroups.PrimeComplementInheritance
public import Nyll.ProCGroups.FiniteGroups.PrimeDegreeAvoidance
public import Nyll.ProCGroups.FiniteGroups.PrimePowerLifts
public import Nyll.ProCGroups.FiniteGroups.ProductClosure
public import Nyll.ProCGroups.FiniteGroups.QuaternionPresentation
public import Nyll.ProCGroups.FiniteGroups.QuotientIntersections
public import Nyll.ProCGroups.FiniteGroups.RegularCharacter
public import Nyll.ProCGroups.FiniteGroups.RootOfUnityMean
public import Nyll.ProCGroups.FiniteGroups.SimpleFactors
public import Nyll.ProCGroups.FiniteGroups.SimpleProductCounterexamples
public import Nyll.ProCGroups.FiniteGroups.SimpleProductDecomposition
public import Nyll.ProCGroups.FiniteGroups.SimpleProductFormation
public import Nyll.ProCGroups.FiniteGroups.SimpleProducts
public import Nyll.ProCGroups.FiniteGroups.SimpleQuotients
public import Nyll.ProCGroups.FiniteGroups.SimpleSubdirectProducts
public import Nyll.ProCGroups.FiniteGroups.SimpleWreathQuotients
public import Nyll.ProCGroups.FiniteGroups.SimpleWreathSeparation
public import Nyll.ProCGroups.FiniteGroups.SolvableComplements
public import Nyll.ProCGroups.FiniteGroups.SolvableFixedPoints
public import Nyll.ProCGroups.FiniteGroups.SolvableHall
public import Nyll.ProCGroups.FiniteGroups.SolvableKernel
public import Nyll.ProCGroups.FiniteGroups.SubdirectExtensions
public import Nyll.ProCGroups.FiniteGroups.SubgroupInterior
public import Nyll.ProCGroups.FiniteGroups.SubnormalFactors
public import Nyll.ProCGroups.FiniteGroups.Supersolvable
public import Nyll.ProCGroups.FiniteGroups.SupersolvableComplement
public import Nyll.ProCGroups.FiniteGroups.SupersolvableFormation
public import Nyll.ProCGroups.FiniteGroups.SupersolvableMaximal
public import Nyll.ProCGroups.FiniteGroups.SupersolvableNormal
public import Nyll.ProCGroups.FiniteGroups.UniqueInvolution
public import Nyll.ProCGroups.FiniteGroups.UniquePrimeSubgroup
public import Nyll.ProCGroups.FiniteGroups.FittingHeight.All

/-!
# Classes of finite groups

This aggregate module exposes the class of all finite groups together with the standard
formations, varieties, and closure properties used to define pro-`C` groups. It also covers
composition factors, Hall systems, solvability criteria, and Frobenius groups.
-/
