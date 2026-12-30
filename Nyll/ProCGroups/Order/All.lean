/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.Basic
public import Nyll.ProCGroups.Order.BinaryProduct
public import Nyll.ProCGroups.Order.CompatibleSequences
public import Nyll.ProCGroups.Order.CountableCosets
public import Nyll.ProCGroups.Order.FiniteIndex
public import Nyll.ProCGroups.Order.GaloisTower
public import Nyll.ProCGroups.Order.IndexFromProjections
public import Nyll.ProCGroups.Order.IndexTower
public import Nyll.ProCGroups.Order.InfinitePrimeIndex
public import Nyll.ProCGroups.Order.OrderHomomorphisms
public import Nyll.ProCGroups.Order.OrderLimits
public import Nyll.ProCGroups.Order.OrderProducts
public import Nyll.ProCGroups.Order.PadicCarry
public import Nyll.ProCGroups.Order.PadicComplement
public import Nyll.ProCGroups.Order.PadicDigitUnits
public import Nyll.ProCGroups.Order.PadicDigits
public import Nyll.ProCGroups.Order.PadicIntegerDigits
public import Nyll.ProCGroups.Order.PadicIntegerSequences
public import Nyll.ProCGroups.Order.PadicPairs
public import Nyll.ProCGroups.Order.PadicProducts
public import Nyll.ProCGroups.Order.PadicResidues
public import Nyll.ProCGroups.Order.PadicSeries
public import Nyll.ProCGroups.Order.PadicSubgroups
public import Nyll.ProCGroups.Order.PrimaryIndecomposable
public import Nyll.ProCGroups.Order.PrimaryProcyclic
public import Nyll.ProCGroups.Order.PrimaryProductOrder
public import Nyll.ProCGroups.Order.PrimeComplements
public import Nyll.ProCGroups.Order.PrimeSupport
public import Nyll.ProCGroups.Order.Procyclic
public import Nyll.ProCGroups.Order.ProcyclicClassification
public import Nyll.ProCGroups.Order.ProcyclicIndex
public import Nyll.ProCGroups.Order.ProcyclicModels
public import Nyll.ProCGroups.Order.ProcyclicQuotients
public import Nyll.ProCGroups.Order.ProcyclicSubgroupOrder
public import Nyll.ProCGroups.Order.ProcyclicSubgroups
public import Nyll.ProCGroups.Order.ProductGenerators
public import Nyll.ProCGroups.Order.ProfiniteIntegerOrder
public import Nyll.ProCGroups.Order.ProfiniteIntegerSequences
public import Nyll.ProCGroups.Order.ProfiniteIntegerSubgroups
public import Nyll.ProCGroups.Order.SequenceQuotient
public import Nyll.ProCGroups.Order.Supernatural
public import Nyll.ProCGroups.Order.SupernaturalDivisors
public import Nyll.ProCGroups.Order.SupernaturalIndex
public import Nyll.ProCGroups.Order.SupernaturalLimits
public import Nyll.ProCGroups.Order.PrimeToIndex

/-!
# Order-theoretic constructions

This aggregate module exposes the lattice operations and finite-index estimates for closed
subgroups, supernatural orders and indices, the classification of procyclic groups,
and concrete models for profinite and p-adic integers.
-/
