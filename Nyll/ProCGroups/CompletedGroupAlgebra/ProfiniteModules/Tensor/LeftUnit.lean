/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearMap

/-!
# The regular module in the first variable

Left multiplication gives the natural left-linear isomorphism between
the completed tensor product with the regular bimodule and the original
profinite left module (Ribes–Zalesskii, Proposition 5.5.3(c,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ] [TopologicalSpace Λ] [IsTopologicalRing Λ]
variable [CompactSpace Λ] [T2Space Λ]
variable [TotallyDisconnectedSpace Λ]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable [ContinuousSMul Λ B] [IsTopologicalAddGroup B] [TotallyDisconnectedSpace B]

omit [IsTopologicalRing Λ] [CompactSpace Λ] [T2Space Λ] [TotallyDisconnectedSpace Λ]
  [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] [IsTopologicalAddGroup B] in
/-- Left multiplication on a module is a middle-linear pairing. -/
theorem middleLinear_leftMul :
    MiddleLinear Λ (fun (r : Λ) (b : B) ↦ r • b) where
  continuous := continuous_smul
  add_left _ _ _ := add_smul _ _ _
  add_right _ _ _ := smul_add _ _ _
  balance r s b := mul_smul s r b

/-- The natural left-linear isomorphism removing the regular bimodule. -/
def leftUnit : CompletedTensor Λ Λ B ≃L[Λ] B := by
  let g : CompletedTensor Λ Λ B →L[Λ] B :=
    middleLinear_leftMul.linearLift (fun (r s : Λ) b ↦ mul_smul r s b)
  let f : B →ₜ+ CompletedTensor Λ Λ B := tmulLeft Λ 1
  let u : CompletedTensor Λ Λ B →ₜ+ B := ⟨g.toLinearMap.toAddMonoidHom, g.continuous⟩
  have he : f.comp u = ContinuousAddMonoidHom.id _ := by
    apply addHom_ext
    intro r b
    change f (g (tmul Λ r b)) = tmul Λ r b
    unfold g
    rw [MiddleLinear.linearLift_tmul]
    change tmul Λ 1 (r • b) = tmul Λ r b
    rw [← tmul_balance]
    change tmul Λ (1 * r) b = _
    rw [one_mul]
  exact
    { g.toLinearMap with
      invFun := f
      left_inv := fun t ↦ DFunLike.congr_fun he t
      right_inv := fun b ↦ (middleLinear_leftMul.lift_tmul (1 : Λ) b).trans (one_smul Λ b)
      continuous_toFun := g.continuous
      continuous_invFun := f.continuous }

/-- The left unit isomorphism on pure tensors. -/
theorem leftUnit_tmul (r : Λ) (b : B) :
    leftUnit (tmul Λ r b) = r • b :=
  middleLinear_leftMul.lift_tmul r b

/-- The inverse sends a left module element to a tensor with one. -/
theorem leftUnit_symm_apply (b : B) : leftUnit.symm b = tmul Λ (1 : Λ) b := rfl

variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable [ContinuousSMul Λ D] [IsTopologicalAddGroup D] [TotallyDisconnectedSpace D]

/-- Naturality of the left unit isomorphism. -/
theorem leftUnit_natural (g : B →L[Λ] D) (t : CompletedTensor Λ Λ B) :
    leftUnit (map (ContinuousLinearMap.id Λᵐᵒᵖ Λ) g t) = g (leftUnit t) := by
  obtain ⟨b, rfl⟩ := (leftUnit (Λ := Λ) (B := B)).symm.surjective t
  rw [ContinuousLinearEquiv.apply_symm_apply, leftUnit_symm_apply, map_tmul]
  exact (leftUnit (Λ := Λ) (B := D)).apply_symm_apply (g b)

end CompletedTensor

end CompletedGroupAlgebra
