/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Carrier

/-!
# Pure tensors

The canonical continuous middle-linear map sends two elements to
evaluation of the balanced pairings on that pair. A commuting left action
on the first module acts in the expected manner on pure tensors.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [LocallyCompactSpace A] [LocallyCompactSpace B]

variable (Λ) in
/-- The pure tensor associated with a pair of module elements. -/
def tmul (a : A) (b : B) : CompletedTensor Λ A B :=
  Additive.ofMul (show PontryaginDual (Multiplicative (BalancedDual Λ A B)) from
    { toFun f := f.toAdd.eval a b
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := BalancedDual.continuous_eval.comp
        ((continuous_toAdd.prodMk continuous_const).prodMk continuous_const) })

/-- Pure tensors act by evaluation. -/
theorem tmul_eval (a : A) (b : B) (f : BalancedDual Λ A B) :
    (tmul Λ a b).eval f = f.eval a b := rfl

variable (Λ)

/-- The pure tensor map is jointly continuous. -/
theorem continuous_tmul : Continuous (Function.uncurry (tmul Λ (A := A) (B := B))) :=
  ModuleDual.continuous_of_uncurry (fun x : A × B ↦ (tmul Λ x.1 x.2).toDual)
    (BalancedDual.continuous_eval.comp
      ((continuous_snd.prodMk continuous_fst.snd).prodMk continuous_fst.fst))

/-- Additivity of pure tensors in the right module. -/
theorem add_tmul (a a' : A) (b : B) :
    tmul Λ (a + a') b = tmul Λ a b + tmul Λ a' b :=
  ext fun f ↦ f.eval_add_left a a' b

/-- Additivity of pure tensors in the left module. -/
theorem tmul_add (a : A) (b b' : B) :
    tmul Λ a (b + b') = tmul Λ a b + tmul Λ a b' :=
  ext fun f ↦ f.eval_add_right a b b'

/-- Pure tensors satisfy the balancing relation for the two actions. -/
theorem tmul_balance (r : Λ) (a : A) (b : B) :
    tmul Λ (MulOpposite.op r • a) b = tmul Λ a (r • b) :=
  ext fun f ↦ f.eval_balance r a b

/-- A pure tensor with zero first factor vanishes. -/
theorem zero_tmul (b : B) : tmul Λ (0 : A) b = 0 :=
  ext fun f ↦ (f.toMap b).toDual.eval_zero

/-- A pure tensor with zero second factor vanishes. -/
theorem tmul_zero (a : A) : tmul Λ a (0 : B) = 0 :=
  ext fun f ↦ congrArg (fun χ : OppositeDual A ↦ χ.eval a) (map_zero f.toMap)

/-- Hold the right module element fixed in the pure tensor map. -/
def tmulLeft (a : A) : B →ₜ+ CompletedTensor Λ A B where
  toFun := tmul Λ a
  map_zero' := tmul_zero Λ a
  map_add' := tmul_add Λ a
  continuous_toFun := (continuous_tmul Λ).comp (continuous_const.prodMk continuous_id)

/-- Hold the left module element fixed in the pure tensor map. -/
def tmulRight (b : B) : A →ₜ+ CompletedTensor Λ A B where
  toFun a := tmul Λ a b
  map_zero' := zero_tmul Λ b
  map_add' a a' := add_tmul Λ a a' b
  continuous_toFun := (continuous_tmul Λ).comp (continuous_id.prodMk continuous_const)

variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]

/-- A commuting left action acts on the first factor
(Ribes–Zalesskii, Proposition 5.5.4(a)). -/
theorem smul_tmul (r : Δ) (a : A) (b : B) :
    tmul Λ (r • a) b = r • tmul Λ a b :=
  ext fun _ ↦ rfl

end CompletedTensor

end CompletedGroupAlgebra
