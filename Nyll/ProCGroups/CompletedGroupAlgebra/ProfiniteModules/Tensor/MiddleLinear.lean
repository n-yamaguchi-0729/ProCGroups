/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Pure

/-!
# Continuous middle-linear maps

The definition records additivity and the balancing relation, exactly
as in Ribes–Zalesskii, §5.5. When the target has a further scalar action,
linearity for those scalars is a separate condition.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

variable (Λ) in
/-- A jointly continuous biadditive map balanced over a ring. -/
structure MiddleLinear (f : A → B → M) : Prop where
  /-- Continuity in both arguments together. -/
  continuous : Continuous (Function.uncurry f)
  /-- Additivity in the first argument. -/
  add_left : ∀ a a' b, f (a + a') b = f a b + f a' b
  /-- Additivity in the second argument. -/
  add_right : ∀ a b b', f a (b + b') = f a b + f a b'
  /-- Transfer of a scalar across the pairing. -/
  balance : ∀ (r : Λ) a b, f (MulOpposite.op r • a) b = f a (r • b)

namespace MiddleLinear

variable {f : A → B → M}

/-- Composition with a continuous additive map preserves middle linearity. -/
theorem comp {N : Type*} [AddCommGroup N] [TopologicalSpace N] (h : MiddleLinear Λ f)
    (g : M →ₜ+ N) : MiddleLinear Λ (fun a b ↦ g (f a b)) where
  continuous := g.continuous.comp h.continuous
  add_left x y z := (congrArg g (h.add_left x y z)).trans (map_add g _ _)
  add_right x y z := (congrArg g (h.add_right x y z)).trans (map_add g _ _)
  balance r a b := congrArg g (h.balance r a b)

/-- Compose with a character to obtain a continuous balanced pairing. -/
theorem character_pairing (h : MiddleLinear Λ f) (χ : ModuleDual M) :
    BalancedDual.IsPairing Λ (fun a b ↦ χ.eval (f a b)) where
  continuous := χ.continuous_eval_right.comp h.continuous
  add_left x y z := (congrArg χ.eval (h.add_left x y z)).trans (χ.eval_add _ _)
  add_right x y z := (congrArg χ.eval (h.add_right x y z)).trans (χ.eval_add _ _)
  balance r a b := congrArg χ.eval (h.balance r a b)

variable [ContinuousConstSMul Λᵐᵒᵖ A]

/-- The pullback of a character to the two arguments of a middle-linear
map. -/
def pull (h : MiddleLinear Λ f) (χ : ModuleDual M) : BalancedDual Λ A B :=
  BalancedDual.ofPairing (h.character_pairing χ)

/-- Evaluation after pullback along a middle-linear map. -/
theorem pull_eval (h : MiddleLinear Λ f) (χ : ModuleDual M) (a : A) (b : B) :
    (h.pull χ).eval a b = χ.eval (f a b) := rfl

/-- Pullback as a continuous additive map from the discrete dual of a
compact target. -/
def pullHom [CompactSpace M] (h : MiddleLinear Λ f) : ModuleDual M →ₜ+ BalancedDual Λ A B where
  toFun := h.pull
  map_zero' := BalancedDual.ext fun _ _ ↦ rfl
  map_add' _ _ := BalancedDual.ext fun _ _ ↦ rfl
  continuous_toFun := continuous_of_discreteTopology

end MiddleLinear

/-- The pure tensor map is continuous and middle linear. -/
theorem CompletedTensor.middleLinear_tmul [ContinuousConstSMul Λᵐᵒᵖ A]
    [LocallyCompactSpace A] [LocallyCompactSpace B] :
    MiddleLinear Λ (CompletedTensor.tmul Λ (A := A) (B := B)) :=
  ⟨CompletedTensor.continuous_tmul Λ, CompletedTensor.add_tmul Λ,
    CompletedTensor.tmul_add Λ, CompletedTensor.tmul_balance Λ⟩

end CompletedGroupAlgebra
