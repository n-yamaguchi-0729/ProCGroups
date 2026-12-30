/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DiscreteAdjunction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.HomTargetAction

/-!
# Linearity and uniqueness of the tensor-Hom adjunction

The coefficient action on the discrete target induces pointwise
actions on both sides. The adjunction preserves these actions and is
uniquely specified by the values on pure tensors (Ribes–Zalesskii,
Proposition 5.5.4(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] targetModule sourceModule target_continuousConstSMul
  source_target_smulCommClass

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module Δ M]
variable [TopologicalSpace Δ] [CompactSpace Δ] [DiscreteTopology M] [ContinuousSMul Δ M]
variable {R : Type*} [Ring R] [Module R M] [SMulCommClass R Δ M] [ContinuousConstSMul R M]

/-- Coefficient compatibility of the adjunction. -/
theorem tensorHomEquiv_smul (r : R) (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    tensorHomEquiv (r • f) = r • tensorHomEquiv f := by
  change (tensorHomEquiv (r • f)).toMap = (r • tensorHomEquiv f).toMap
  apply linearMap_ext
  intro a b
  change tensorHomEquiv (r • f) (tmul Λ a b) = r • tensorHomEquiv f (tmul Λ a b)
  rw [tensorHomEquiv_tmul, tensorHomEquiv_tmul]
  rfl

/-- The tensor-Hom isomorphism of topological coefficient modules. -/
def tensorHomLinearEquiv : CompactOpenHom Λ B (CompactOpenHom Δ A M) ≃L[R]
    CompactOpenHom Δ (CompletedTensor Λ A B) M :=
  ⟨tensorHomEquiv.toAddEquiv.toLinearEquiv tensorHomEquiv_smul,
    tensorHomEquiv.continuous, tensorHomEquiv.symm.continuous⟩

variable (R) in
/-- The defining identity of the linear tensor-Hom isomorphism. -/
theorem tensorHomLinearEquiv_tmul (f : CompactOpenHom Λ B (CompactOpenHom Δ A M))
    (a : A) (b : B) : tensorHomLinearEquiv (R := R) f (tmul Λ a b) = f b a :=
  tensorHomEquiv_tmul f a b

/-- There is a unique coefficient-module isomorphism with the stated
effect on all pure tensors. -/
theorem existsUnique_tensorHomLinearEquiv :
    ∃! e : CompactOpenHom Λ B (CompactOpenHom Δ A M) ≃L[R]
      CompactOpenHom Δ (CompletedTensor Λ A B) M, ∀ f a b, e f (tmul Λ a b) = f b a := by
  refine ⟨tensorHomLinearEquiv, tensorHomLinearEquiv_tmul R, ?_⟩
  intro e he
  apply ContinuousLinearEquiv.ext
  funext f
  change (e f).toMap = (tensorHomLinearEquiv (R := R) f).toMap
  exact linearMap_ext fun a b ↦ (he f a b).trans (tensorHomEquiv_tmul f a b).symm

end CompletedTensor

end CompletedGroupAlgebra
