/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualOrdinaryFaithfulness
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualProGroupFaithfulness
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAbelianizationMonotonicity
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientTransport
public import Nyll.ProCGroups.ProC.MaximalQuotients.ConjugationComparison
public import Nyll.ProCGroups.ProC.MaximalQuotients.Definitions
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualIdempotence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.SubgroupComparison
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientAction
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualSigmaPower
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAbelianizationPrimePowers
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPowerDetection
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeToDescent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticCyclicCharacters
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.CofinalCyclicStabilizers
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAbelianKernelIntersection
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAllPrimes
public import Nyll.ProCGroups.ProC.MaximalQuotients.SigmaFixedPrimeCharacters
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCCore
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCMaximality
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.All

/-!
# Maximal pro-\(C\) quotients

This aggregate exports the universal-property definition of a maximal pro-\(C\) quotient, its
construction from the intersection of all admissible kernels, and the resulting factorization
theorems.
-/
