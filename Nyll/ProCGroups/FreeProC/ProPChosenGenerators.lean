/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ConcreteMagnus

/-!
# The original chosen generators in the actual metabelian quotient

This shared named family retains the original source data in the conjugacy, centralizer, and
IA rigidity statements.
-/

@[expose] public section

namespace CrowellExactSequence

open ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

/-- The image of the original chosen free generator in the actual metabelian quotient. -/
noncomputable def freeProPChosenMetabelianGenerator (i : ULift.{u} (Fin r)) :
    MaxSolvQuot sourceData.carrier 2 :=
  toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)

end CrowellExactSequence
