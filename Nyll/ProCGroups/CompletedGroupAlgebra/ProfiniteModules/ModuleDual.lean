/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.DiscreteBidual
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# The right character module of a left module

The additive group is the Pontryagin dual with its compact-open topology.
For profinite modules and discrete modules over a profinite ring the values
land in the rational circle. Using the full circle also allows the scalar
action to be used before total disconnectedness has been established.
See Ribes–Zalesskii, §5.1, duality between discrete and profinite modules.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Duality

/-- The character group of an additive topological group, written additively. -/
def ModuleDual (M : Type*) [AddCommGroup M] [TopologicalSpace M] :=
  Additive (PontryaginDual (Multiplicative M))
  deriving AddCommGroup, TopologicalSpace

namespace ModuleDual

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

instance : T2Space (ModuleDual M) :=
  inferInstanceAs (T2Space (PontryaginDual (Multiplicative M)))

instance : IsTopologicalAddGroup (ModuleDual M) :=
  inferInstanceAs (IsTopologicalAddGroup (Additive (PontryaginDual (Multiplicative M))))

instance [CompactSpace M] : DiscreteTopology (ModuleDual M) :=
  inferInstanceAs (DiscreteTopology (Additive (PontryaginDual (Multiplicative M))))

instance [DiscreteTopology M] : CompactSpace (ModuleDual M) :=
  inferInstanceAs (CompactSpace (Additive (PontryaginDual (Multiplicative M))))

/-- The continuous circle-valued homomorphism underlying a character. -/
def character (χ : ModuleDual M) : PontryaginDual (Multiplicative M) :=
  Additive.toMul χ

/-- Evaluate a character at a module element. -/
def eval (χ : ModuleDual M) (x : M) : Circle :=
  χ.character (Multiplicative.ofAdd x)

/-- Equality is detected by all evaluations. -/
@[ext] theorem ext {χ ψ : ModuleDual M} (h : ∀ x, χ.eval x = ψ.eval x) : χ = ψ :=
  congrArg Additive.ofMul (show χ.character = ψ.character from
    PontryaginDual.ext fun x ↦ h x.toAdd)

/-- Evaluation in the original variable is continuous. -/
theorem continuous_eval_right (χ : ModuleDual M) : Continuous χ.eval :=
  χ.character.continuous.comp continuous_ofAdd

/-- Evaluation in the dual variable is continuous. -/
theorem continuous_eval_left (x : M) : Continuous (fun χ : ModuleDual M ↦ χ.eval x) :=
  continuous_eval_const (F := Multiplicative M →ₜ* Circle) (Multiplicative.ofAdd x)

/-- Joint continuity of the evaluation pairing for a locally compact source. -/
theorem continuous_eval_pair [LocallyCompactSpace M] :
    Continuous (fun z : ModuleDual M × M ↦ z.1.eval z.2) :=
  continuous_eval (F := Multiplicative M →ₜ* Circle)

/-- The zero character is identically one. -/
theorem zero_eval (x : M) : (0 : ModuleDual M).eval x = 1 := rfl

/-- Addition of characters is multiplication of their values. -/
theorem add_eval (χ ψ : ModuleDual M) (x : M) :
    (χ + ψ).eval x = χ.eval x * ψ.eval x := rfl

/-- Every character maps zero to one. -/
theorem eval_zero (χ : ModuleDual M) : χ.eval 0 = 1 := map_one χ.character

/-- A character takes sums to products. -/
theorem eval_add (χ : ModuleDual M) (x y : M) :
    χ.eval (x + y) = χ.eval x * χ.eval y :=
  map_mul χ.character (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

variable {R : Type*} [Ring R] [Module R M] [ContinuousConstSMul R M]

/-- The action of the opposite ring by precomposition with scalar multiplication. -/
instance : Module Rᵐᵒᵖ (ModuleDual M) where
  smul r χ := Additive.ofMul (show PontryaginDual (Multiplicative M) from
    { toFun x := χ.eval (r.unop • x.toAdd)
      map_one' := by
        change χ.eval (r.unop • 0) = 1
        rw [smul_zero, eval_zero]
      map_mul' x y := by
        change χ.eval (r.unop • (x.toAdd + y.toAdd)) = _
        rw [smul_add, eval_add]
      continuous_toFun :=
        χ.continuous_eval_right.comp ((continuous_const_smul _).comp continuous_toAdd) })
  one_smul χ := ext fun x ↦ congrArg χ.eval (one_smul R x)
  mul_smul r s χ := ext fun x ↦ congrArg χ.eval (mul_smul s.unop r.unop x)
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul r s χ := ext fun x ↦
    (congrArg χ.eval (add_smul r.unop s.unop x)).trans (eval_add _ _ _)
  zero_smul χ := ext fun x ↦
    (congrArg χ.eval (zero_smul R x)).trans χ.eval_zero

/-- Scalar action on the dual is transposed scalar action on the underlying module. -/
theorem smul_eval (r : Rᵐᵒᵖ) (χ : ModuleDual M) (x : M) :
    (r • χ).eval x = χ.eval (r.unop • x) := rfl

end ModuleDual

end CompletedGroupAlgebra
