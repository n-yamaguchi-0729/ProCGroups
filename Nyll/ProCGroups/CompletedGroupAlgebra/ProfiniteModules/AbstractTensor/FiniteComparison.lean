/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.Naturality

/-!
# Finite tensors are already complete

On a pair of finite modules, the algebraic tensor product is finite
and discrete. The two universal properties identify it canonically
with the completed tensor product (Ribes–Zalesskii, Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]

/-- The discrete topology for finite tensor stages, installed locally. -/
@[instance_reducible] def discreteSpace : TopologicalSpace (AbstractTensor Λ A B) := ⊥

attribute [local instance] discreteSpace

/-- The chosen finite-stage topology is discrete. -/
theorem discreteTopology : DiscreteTopology (AbstractTensor Λ A B) := ⟨rfl⟩

attribute [local instance] discreteTopology

variable [TopologicalSpace A] [TopologicalSpace B] [Finite A] [Finite B]
  [DiscreteTopology A] [DiscreteTopology B]

variable (Λ) in
omit [Finite A] [Finite B] in
/-- Pure tensors form a continuous pairing into the discrete tensor
product for finite modules. -/
theorem middleLinear_tmul : MiddleLinear Λ (tmul (A := A) (B := B) Λ) :=
  ⟨continuous_of_discreteTopology, add_tmul Λ, tmul_add Λ, tmul_balance Λ⟩

variable [ContinuousConstSMul Λᵐᵒᵖ A]

/-- The algebraic and completed tensor products of finite modules are
canonically isomorphic. -/
def finiteEquiv : AbstractTensor Λ A B ≃ₜ+ CompletedTensor Λ A B := by
  let h := middleLinear_tmul (A := A) (B := B) Λ
  let v : AbstractTensor Λ A B →ₜ+ CompletedTensor Λ A B :=
    ⟨completionMap Λ, continuous_of_discreteTopology⟩
  have hl : h.lift.toAddMonoidHom.comp (completionMap Λ) = AddMonoidHom.id _ :=
    AbstractTensor.ext fun a b ↦ h.lift_tmul a b
  have hr : v.comp h.lift = ContinuousAddMonoidHom.id _ :=
    CompletedTensor.addHom_ext fun a b ↦ congrArg v (h.lift_tmul a b)
  exact
    { toFun := v
      invFun := h.lift
      left_inv := fun t ↦ DFunLike.congr_fun hl t
      right_inv := fun t ↦ DFunLike.congr_fun hr t
      map_add' := map_add v
      continuous_toFun := v.continuous
      continuous_invFun := h.lift.continuous }

/-- The forward comparison is the canonical map into the completion. -/
theorem finiteEquiv_apply (t : AbstractTensor Λ A B) :
    finiteEquiv t = completionMap Λ t := rfl

/-- The inverse is specified by the abstract pure tensors. -/
theorem finiteEquiv_symm_tmul (a : A) (b : B) :
    (finiteEquiv (Λ := Λ) (A := A) (B := B)).symm (CompletedTensor.tmul Λ a b) = tmul Λ a b :=
  (middleLinear_tmul Λ).lift_tmul a b

/-- Completion preserves finiteness of the two factors. -/
instance : Finite (CompletedTensor Λ A B) :=
  Finite.of_surjective _ (finiteEquiv (Λ := Λ) (A := A) (B := B)).surjective

end AbstractTensor

end CompletedGroupAlgebra
