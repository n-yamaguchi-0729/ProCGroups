/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.OppositeDual
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualHom

/-!
# The two evaluation homomorphisms

For a locally compact source evaluation on characters gives a continuous
linear homomorphism to the double dual, with either order of the two dual
constructions.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace OppositeDual

variable {R A : Type*} [Ring R] [AddCommGroup A] [TopologicalSpace A]

/-- Evaluation on a fixed point as an additive character of the dual. -/
def evaluate (a : A) : ModuleDual (ModuleDual A) :=
  Additive.ofMul (show PontryaginDual (Multiplicative (ModuleDual A)) from
    { toFun χ := χ.toAdd.eval a
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := (ModuleDual.continuous_eval_left a).comp continuous_toAdd })

/-- The character obtained by evaluation has the expected value. -/
theorem evaluate_apply (a : A) (χ : ModuleDual A) : (evaluate a).eval χ = χ.eval a := rfl

variable [LocallyCompactSpace A]

/-- Evaluation is continuous for the compact-open topology. -/
theorem continuous_evaluate : Continuous (evaluate : A → ModuleDual (ModuleDual A)) :=
  ModuleDual.continuous_of_uncurry _
    (ModuleDual.continuous_eval_pair.comp (continuous_snd.prodMk continuous_fst))

variable (R A)

/-- Evaluation as a left-linear map out of a left module. -/
def leftEvaluation [Module R A] [ContinuousConstSMul R A] :
    A →L[R] OppositeDual (ModuleDual A) where
  toFun := evaluate
  map_add' x y := ext fun χ ↦ χ.eval_add x y
  map_smul' _ _ := ext fun _ ↦ rfl
  cont := continuous_evaluate

/-- Evaluation as a right-linear map out of a right module. -/
def rightEvaluation [Module Rᵐᵒᵖ A] [ContinuousConstSMul Rᵐᵒᵖ A] :
    A →L[Rᵐᵒᵖ] ModuleDual (OppositeDual A) where
  toFun := evaluate
  map_add' x y := ModuleDual.ext fun χ ↦ ModuleDual.eval_add (M := A) χ x y
  map_smul' _ _ := ModuleDual.ext fun _ ↦ rfl
  cont := continuous_evaluate

/-- Evaluation on the left identifies a profinite module with its double dual. -/
def leftProfiniteEquiv [Module R A] [ContinuousConstSMul R A]
    [IsTopologicalAddGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] :
    A ≃L[R] OppositeDual (ModuleDual A) := ModuleBidual.profiniteEquiv R A

/-- Evaluation on the right identifies a profinite module with its double dual. -/
def rightProfiniteEquiv [Module Rᵐᵒᵖ A] [ContinuousConstSMul Rᵐᵒᵖ A]
    [IsTopologicalAddGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] :
    A ≃L[Rᵐᵒᵖ] ModuleDual (OppositeDual A) := ModuleBidual.profiniteEquiv Rᵐᵒᵖ A

/-- Evaluation on the left identifies a discrete module over a compact ring
with its double dual. -/
def leftDiscreteEquiv [Module R A] [TopologicalSpace R] [CompactSpace R]
    [ContinuousSMul R A] [DiscreteTopology A] :
    A ≃L[R] OppositeDual (ModuleDual A) := ModuleBidual.discreteEquiv R A

/-- Evaluation on the right identifies a discrete module over a compact ring
with its double dual. -/
def rightDiscreteEquiv [Module Rᵐᵒᵖ A] [TopologicalSpace R] [CompactSpace R]
    [ContinuousSMul Rᵐᵒᵖ A] [DiscreteTopology A] :
    A ≃L[Rᵐᵒᵖ] ModuleDual (OppositeDual A) := ModuleBidual.discreteEquiv Rᵐᵒᵖ A

end OppositeDual

end CompletedGroupAlgebra
