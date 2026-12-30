/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Pure

/-!
# Coefficient actions from the second tensor factor

An additional scalar action on the second module, commuting with its
left action, induces a continuous action on the tensor product. We
supply a named module structure to allow a choice of factor when both
factors carry such actions (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable {Δ : Type*} [Ring Δ] [Module Δ B] [SMulCommClass Δ Λ B]
  [ContinuousConstSMul Δ B]

namespace SecondAction

open BalancedDual

/-- Precomposition in the second argument with multiplication by a
commuting scalar. -/
def pull (d : Δ) (f : BalancedDual Λ A B) : BalancedDual Λ A B :=
  let u : B →L[Λ] B := {
    toFun y := d • y
    map_add' y z := smul_add d y z
    map_smul' r y := smul_comm d r y
    cont := continuous_const_smul d }
  ofMap (f.toMap.comp u)

local instance : Module Δᵐᵒᵖ (BalancedDual Λ A B) where
  smul d f := pull d.unop f
  one_smul f := BalancedDual.ext fun a b ↦ congrArg (f.eval a) (one_smul Δ b)
  mul_smul d e f := BalancedDual.ext fun a b ↦
    congrArg (f.eval a) (mul_smul e.unop d.unop b)
  smul_zero _ := BalancedDual.ext fun _ _ ↦ rfl
  smul_add _ _ _ := BalancedDual.ext fun _ _ ↦ rfl
  add_smul d e f := BalancedDual.ext fun a b ↦
    (congrArg (f.eval a) (add_smul d.unop e.unop b)).trans (f.eval_add_right _ _ _)
  zero_smul f := BalancedDual.ext fun a b ↦
    (congrArg (f.eval a) (zero_smul Δ b)).trans
      (congrArg (fun χ : OppositeDual A ↦ χ.eval a) (map_zero f.toMap))

variable [LocallyCompactSpace A] [LocallyCompactSpace B]

local instance : ContinuousConstSMul Δᵐᵒᵖ (BalancedDual Λ A B) where
  continuous_const_smul d := continuous_of_uncurry _
    (continuous_eval.comp
      ((continuous_fst.fst.prodMk (continuous_fst.snd.const_smul d.unop)).prodMk continuous_snd))

local instance [TopologicalSpace Δ] [ContinuousSMul Δ B] :
    ContinuousSMul Δᵐᵒᵖ (BalancedDual Λ A B) where
  continuous_smul := continuous_of_uncurry _ (continuous_eval.comp
    ((continuous_fst.fst.snd.prodMk
      ((MulOpposite.continuous_unop.comp continuous_fst.fst.fst).smul continuous_fst.snd)).prodMk
        continuous_snd))

/-- Use the action of the coefficient ring on the second factor. -/
@[instance_reducible] def module : Module Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (Module Δ (OppositeDual (BalancedDual Λ A B)))

attribute [local instance] module

/-- The action transferred from the second module acts through that
module on generators. -/
theorem tmul_smul (d : Δ) (a : A) (b : B) :
    tmul Λ a (d • b) = d • tmul Λ a b := CompletedTensor.ext fun _ ↦ rfl

/-- Continuity for each fixed scalar. -/
theorem continuousConstSMul : ContinuousConstSMul Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (ContinuousConstSMul Δ (OppositeDual (BalancedDual Λ A B)))

/-- Joint continuity for the induced action on a completed tensor product. -/
theorem continuousSMul [TopologicalSpace Δ] [ContinuousSMul Δ B]
    [CompactSpace A] [CompactSpace B] : ContinuousSMul Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (ContinuousSMul Δ (OppositeDual (BalancedDual Λ A B)))

end SecondAction

end CompletedTensor

end CompletedGroupAlgebra
