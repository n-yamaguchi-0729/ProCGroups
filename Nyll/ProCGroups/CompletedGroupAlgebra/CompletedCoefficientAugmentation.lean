/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.Completed.ProCIntegerCoefficients.Augmentation

/-! # The augmentation retracts the completed coefficient map -/

@[expose] public section

namespace FoxDifferential

open CompletedGroupAlgebra
open ProCGroups ProCGroups.Completion

universe u

variable (C : FiniteGroupClass.{u}) [FiniteGroupClass.ContainsTrivialQuotients C]
variable (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The completed augmentation fixes every scalar coefficient. -/
theorem zcCompletedGroupAlgebraAugmentation_coeffMap (a : ZCCoeff C) :
    zcCompletedGroupAlgebraAugmentation C H (zcCompletedGroupAlgebraCoeffMap C H a) = a := by
  ext i
  rw [proCIntegerProj_zcCompletedGroupAlgebraAugmentation_eq_stage
    (i := (i, zcCompletedGroupAlgebraTopIndex C H))]
  rw [zcCompletedGroupAlgebraProjection_coeffMap]
  exact modNCompletedGroupAlgebraStageAugmentationInClass_single i.modulus H C
    (zcCompletedGroupAlgebraTopIndex C H) 1 (proCIntegerProj (C := C) i a)

end FoxDifferential
