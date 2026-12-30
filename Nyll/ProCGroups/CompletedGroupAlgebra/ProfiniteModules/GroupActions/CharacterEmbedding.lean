/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Embedding a discrete abelian group in a discrete divisible group

Use all rational circle characters as coordinates. The power is given
the discrete topology so that it may be used as the target of coinduction
in the discrete group module category.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

/-- A discrete divisible abelian group containing the given group by
character evaluation. -/
def DivisiblePower (M : Type*) [AddCommGroup M] :=
  CharacterModule M → AddCircle (1 : ℚ)
  deriving AddCommGroup

variable (M : Type*) [AddCommGroup M]

instance : TopologicalSpace (DivisiblePower M) := ⊥

instance : DiscreteTopology (DivisiblePower M) := ⟨rfl⟩

instance : IsDivisibleBy (DivisiblePower M) ℤ :=
  inferInstanceAs (IsDivisibleBy (CharacterModule M → AddCircle (1 : ℚ)) ℤ)

variable [TopologicalSpace M] [DiscreteTopology M]

/-- Evaluation at all characters as a continuous additive homomorphism. -/
def characterEvaluation : M →ₜ+ DivisiblePower M where
  toFun x := fun χ : CharacterModule M ↦ χ x
  map_zero' := funext fun χ ↦ map_zero χ
  map_add' x y := funext fun χ ↦ map_add χ x y
  continuous_toFun := continuous_of_discreteTopology

/-- Rational circle characters separate points, so evaluation is injective. -/
theorem characterEvaluation_injective : Function.Injective (characterEvaluation M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact CharacterModule.eq_zero_of_character_apply fun χ ↦
    congrFun (show (fun c : CharacterModule M ↦ c x) = (fun _ ↦ 0) from hx) χ

end GroupModule

end CompletedGroupAlgebra
