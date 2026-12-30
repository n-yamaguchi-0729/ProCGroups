/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SecondAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map

/-!
# The regular module in the second variable

Right multiplication identifies the completed tensor product with
the original profinite right module. The isomorphism is right linear
for the right action on the regular bimodule (Ribes–Zalesskii,
Proposition 5.5.3(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ] [TopologicalSpace Λ] [IsTopologicalRing Λ]
variable [CompactSpace Λ] [T2Space Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]

omit [IsTopologicalRing Λ] [CompactSpace Λ] [T2Space Λ] [CompactSpace A] [T2Space A]
  [TotallyDisconnectedSpace A] [IsTopologicalAddGroup A] in
/-- Multiplication of a module element on the right is middle linear. -/
theorem middleLinear_rightMul :
    MiddleLinear Λ (fun (a : A) (r : Λ) ↦ MulOpposite.op r • a) where
  continuous := (MulOpposite.continuous_op.comp continuous_snd).smul continuous_fst
  add_left _ _ _ := smul_add _ _ _
  add_right _ _ _ := add_smul _ _ _
  balance r a s := (mul_smul (MulOpposite.op s) (MulOpposite.op r) a).symm

/-- The unit isomorphism on underlying topological abelian groups. -/
def rightUnitAdd : CompletedTensor Λ A Λ ≃ₜ+ A := by
  let g : CompletedTensor Λ A Λ →ₜ+ A := middleLinear_rightMul.lift
  let f : A →ₜ+ CompletedTensor Λ A Λ := tmulRight Λ 1
  have he : f.comp g = ContinuousAddMonoidHom.id _ := by
    apply addHom_ext
    intro a r
    change f (g (tmul Λ a r)) = tmul Λ a r
    unfold g
    rw [MiddleLinear.lift_tmul]
    change tmul Λ (MulOpposite.op r • a) 1 = tmul Λ a r
    rw [tmul_balance, smul_eq_mul, mul_one]
  exact
    { toFun := g
      invFun := f
      left_inv := fun t ↦ DFunLike.congr_fun he t
      right_inv := fun a ↦ (middleLinear_rightMul.lift_tmul a (1 : Λ)).trans
        (one_smul Λᵐᵒᵖ a)
      map_add' := map_add g
      continuous_toFun := g.continuous
      continuous_invFun := f.continuous }

omit [IsTopologicalRing Λ] in
/-- The unit isomorphism acts on pure tensors by right multiplication. -/
theorem rightUnitAdd_tmul (a : A) (r : Λ) :
    rightUnitAdd (tmul Λ a r) = MulOpposite.op r • a :=
  middleLinear_rightMul.lift_tmul a r

attribute [local instance] SecondAction.module

/-- Tensoring a profinite right module by the regular bimodule recovers
that right module. -/
def rightUnit : CompletedTensor Λ A Λ ≃L[Λᵐᵒᵖ] A := by
  let e : A ≃ₜ+ CompletedTensor Λ A Λ := rightUnitAdd.symm
  have hs : ∀ (s : Λᵐᵒᵖ) a, e (s • a) = s • e a := by
    intro s a
    change tmul Λ (MulOpposite.op s.unop • a) 1 = s • tmul Λ a 1
    rw [tmul_balance, smul_eq_mul, mul_one, ← SecondAction.tmul_smul]
    change tmul Λ a s.unop = tmul Λ a (1 * s.unop)
    rw [one_mul]
  exact (show A ≃L[Λᵐᵒᵖ] CompletedTensor Λ A Λ from
    ⟨e.toAddEquiv.toLinearEquiv hs, e.continuous, e.symm.continuous⟩).symm

/-- The right-linear unit isomorphism on pure tensors. -/
theorem rightUnit_tmul (a : A) (r : Λ) :
    rightUnit (tmul Λ a r) = MulOpposite.op r • a :=
  rightUnitAdd_tmul a r

/-- The inverse sends a right module element to a tensor with one. -/
theorem rightUnit_symm_apply (a : A) : rightUnit.symm a = tmul Λ a (1 : Λ) := rfl

variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]

/-- Naturality of the right unit isomorphism. -/
theorem rightUnit_natural (f : A →L[Λᵐᵒᵖ] C) (t : CompletedTensor Λ A Λ) :
    rightUnit (map f (ContinuousLinearMap.id Λ Λ) t) = f (rightUnit t) := by
  obtain ⟨a, rfl⟩ := (rightUnit (Λ := Λ) (A := A)).symm.surjective t
  rw [ContinuousLinearEquiv.apply_symm_apply, rightUnit_symm_apply, map_tmul]
  exact (rightUnit (Λ := Λ) (A := C)).apply_symm_apply (f a)

end CompletedTensor

end CompletedGroupAlgebra
