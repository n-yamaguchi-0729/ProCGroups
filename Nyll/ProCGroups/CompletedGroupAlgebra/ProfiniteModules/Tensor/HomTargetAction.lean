/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.HomSourceAction

/-!
# Coefficients on the target of continuous Hom

The pointwise coefficient action commutes with the action given by
precomposition. This gives the coefficient modules in the adjunction
of Ribes–Zalesskii, Proposition 5.5.4(c).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]
variable [Module Δ A] [Module Λᵐᵒᵖ A] [SMulCommClass Δ Λᵐᵒᵖ A] [ContinuousConstSMul Λᵐᵒᵖ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module Δ M]
variable [IsTopologicalAddGroup M]
variable {R : Type*} [Ring R] [Module R M] [SMulCommClass R Δ M] [ContinuousConstSMul R M]

/-- Scalar multiplication on the target by a commuting scalar. -/
def mulLeft (r : R) : M →L[Δ] M where
  toFun m := r • m
  map_add' _ _ := smul_add _ _ _
  map_smul' d m := smul_comm r d m
  cont := continuous_const_smul _

/-- The module structure acting on the values of maps. -/
@[instance_reducible] def targetModule : Module R (CompactOpenHom Δ A M) where
  smul r := postcomp A (mulLeft r)
  one_smul f := ext fun a ↦ one_smul R (f a)
  mul_smul r s f := ext fun a ↦ mul_smul r s (f a)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r f g := ext fun a ↦ smul_add r (f a) (g a)
  add_smul r s f := ext fun a ↦ add_smul r s (f a)
  zero_smul f := ext fun a ↦ zero_smul R (f a)

attribute [local instance] targetModule

/-- Evaluation of the pointwise action. -/
theorem target_smul_apply (r : R) (f : CompactOpenHom Δ A M) (a : A) :
    (r • f) a = r • f a := rfl

/-- The target action is continuous for each scalar. -/
theorem target_continuousConstSMul : ContinuousConstSMul R (CompactOpenHom Δ A M) where
  continuous_const_smul r := (postcomp A (mulLeft r)).continuous

/-- Joint continuity of the target action. -/
theorem target_continuousSMul [LocallyCompactSpace A] [TopologicalSpace R]
    [ContinuousSMul R M] : ContinuousSMul R (CompactOpenHom Δ A M) where
  continuous_smul := continuous_of_uncurry
    (continuous_fst.fst.smul (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))

attribute [local instance] sourceModule

/-- The two actions commute. -/
theorem source_target_smulCommClass :
    SMulCommClass R Λ (CompactOpenHom Δ A M) where
  smul_comm _ _ _ := ext fun _ ↦ rfl

end CompactOpenHom

end CompletedGroupAlgebra
