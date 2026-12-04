/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbFaithfulness
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFree
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithful
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimnessAndTorsion
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Abelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.All
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableCriterion


public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianCovers
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFreeEquivalence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedAbelianCoverAction
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedAbelianTestCover
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedCoverCoefficientTransport
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RetainedProPAbelianCover
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SolvableQuotientEquivalence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianSplitSolvableSlim
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.All
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.PerfectKernel
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.PrimaryAbelianizationActions
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableQuotient
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.RelativeDerivedFixedPoints
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaCentralizers
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaFixedPoints
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaQuotientCentralizerCriterion
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaResidualKernel
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimEquivalence

/-!
# Pro C Groups / Finite Step Solvable Quotients

This module formalizes the general constructions for finite-step solvable quotients.
It also supplies the general ab-faithfulness, ab-torsion-freeness and slimness criteria
used by geometric and arithmetic libraries.
-/
