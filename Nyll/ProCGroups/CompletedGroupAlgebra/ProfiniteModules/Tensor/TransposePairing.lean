/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.PairingContinuity

/-!
# Transposing a balanced pairing

A balanced pairing can be curried as a homomorphism on the right
module, or as a homomorphism on the left module. This permits symmetric
arguments without changing the ring to its double opposite.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace BalancedDual

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [LocallyCompactSpace A] [LocallyCompactSpace B]
variable [ContinuousConstSMul Λ B]

omit [ContinuousConstSMul Λ B] in
/-- Hold the first argument of a pairing fixed to get a character of
the second module. -/
def evalLeft (f : BalancedDual Λ A B) (a : A) : ModuleDual B :=
  Additive.ofMul (show PontryaginDual (Multiplicative B) from
    { toFun b := f.eval a b.toAdd
      map_one' := congrArg (fun χ : OppositeDual A ↦ χ.eval a) (map_zero f.toMap)
      map_mul' _ _ := f.eval_add_right _ _ _
      continuous_toFun := f.isPairing_eval.continuous.comp
        (continuous_const.prodMk continuous_toAdd) })

/-- The right-linear map to the dual of the second module. -/
def transpose (f : BalancedDual Λ A B) : A →L[Λᵐᵒᵖ] ModuleDual B where
  toFun := f.evalLeft
  map_add' a a' := ModuleDual.ext fun b ↦ f.eval_add_left a a' b
  map_smul' r a := ModuleDual.ext fun b ↦ f.eval_balance r.unop a b
  cont := ModuleDual.continuous_of_uncurry _ f.isPairing_eval.continuous

/-- Recover the original values on evaluation. -/
theorem transpose_eval (f : BalancedDual Λ A B) (a : A) (b : B) :
    (f.transpose a).eval b = f.eval a b := rfl

/-- A continuous right-linear map to the dual gives a balanced pairing. -/
def ofTranspose (g : A →L[Λᵐᵒᵖ] ModuleDual B) : BalancedDual Λ A B :=
  ofPairing (f := fun a b ↦ (g a).eval b)
    { continuous := ModuleDual.continuous_eval_pair.comp
        ((g.continuous.comp continuous_fst).prodMk continuous_snd)
      add_left a a' b := congrArg (fun χ : ModuleDual B ↦ χ.eval b) (map_add g a a')
      add_right a b b' := (g a).eval_add b b'
      balance r a b :=
        congrArg (fun χ : ModuleDual B ↦ χ.eval b) (map_smul g (MulOpposite.op r) a) }

/-- The alternative currying of the group of continuous balanced pairings. -/
def transposeEquiv : CompactOpenHom Λᵐᵒᵖ A (ModuleDual B) ≃+ BalancedDual Λ A B where
  toFun g := ofTranspose g.toMap
  invFun f := CompactOpenHom.ofMap f.transpose
  left_inv _ := CompactOpenHom.ext fun _ ↦ ModuleDual.ext fun _ ↦ rfl
  right_inv _ := ext fun _ _ ↦ rfl
  map_add' _ _ := ext fun _ _ ↦ rfl

end BalancedDual

end CompletedGroupAlgebra
