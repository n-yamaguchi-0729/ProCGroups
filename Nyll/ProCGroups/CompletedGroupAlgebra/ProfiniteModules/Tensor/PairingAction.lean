/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.PairingContinuity

/-!
# Actions on the dual of a tensor product

A commuting left action on the right factor module induces a right
action on the group of balanced pairings. Joint continuity on the first
module yields joint continuity on pairings by uncurrying.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace BalancedDual

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]

/-- Precompose a pairing in its first argument by left multiplication
with a commuting scalar. -/
def act (d : Δ) (f : BalancedDual Λ A B) : BalancedDual Λ A B :=
  let u : A →L[Λᵐᵒᵖ] A := {
    toFun x := d • x
    map_add' x y := smul_add d x y
    map_smul' r x := smul_comm d r x
    cont := continuous_const_smul d }
  ofMap ((OppositeDual.map u).comp f.toMap)

/-- The right action is precomposition in the first argument. -/
theorem act_eval (d : Δ) (f : BalancedDual Λ A B) (a : A) (b : B) :
    (act d f).eval a b = f.eval (d • a) b := rfl

instance : Module Δᵐᵒᵖ (BalancedDual Λ A B) where
  smul d f := act d.unop f
  one_smul f := ext fun a b ↦ congrArg (fun x ↦ f.eval x b) (one_smul Δ a)
  mul_smul d e f := ext fun a b ↦ congrArg (fun x ↦ f.eval x b) (mul_smul e.unop d.unop a)
  smul_zero _ := ext fun _ _ ↦ rfl
  smul_add _ _ _ := ext fun _ _ ↦ rfl
  add_smul d e f := ext fun a b ↦
    (congrArg (fun x ↦ f.eval x b) (add_smul d.unop e.unop a)).trans (f.eval_add_left _ _ _)
  zero_smul f := ext fun a b ↦
    (congrArg (fun x ↦ f.eval x b) (zero_smul Δ a)).trans (f.toMap b).toDual.eval_zero

/-- Evaluation of the right action. -/
theorem smul_eval (d : Δᵐᵒᵖ) (f : BalancedDual Λ A B) (a : A) (b : B) :
    (d • f).eval a b = f.eval (d.unop • a) b := rfl

variable [LocallyCompactSpace A] [LocallyCompactSpace B]

instance : ContinuousConstSMul Δᵐᵒᵖ (BalancedDual Λ A B) where
  continuous_const_smul d := continuous_of_uncurry _
    (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.const_smul d.unop)))

instance [TopologicalSpace Δ] [ContinuousSMul Δ A] :
    ContinuousSMul Δᵐᵒᵖ (BalancedDual Λ A B) where
  continuous_smul := continuous_of_uncurry _ (continuous_eval.comp
    ((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk
      ((MulOpposite.continuous_unop.comp continuous_fst.fst.fst).smul continuous_snd)))

end BalancedDual

end CompletedGroupAlgebra
