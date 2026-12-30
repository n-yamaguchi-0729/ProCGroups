/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MapAdditivity

/-!
# Binary direct sums in the first factor

Completed tensor products distribute over finite biproducts
(Ribes–Zalesskii, Proposition 5.5.3(b,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]

/-- The additive splitting over a binary direct sum in the first
variable, induced by the projections. -/
def sumLeft : CompletedTensor Λ (A × C) B ≃ₜ+ CompletedTensor Λ A B × CompletedTensor Λ C B := by
  let e := ContinuousLinearMap.id Λ B
  let u := (map (ContinuousLinearMap.fst Λᵐᵒᵖ A C) e).prod
    (map (ContinuousLinearMap.snd Λᵐᵒᵖ A C) e)
  let i := (map (ContinuousLinearMap.inl Λᵐᵒᵖ A C) e)
  let j := (map (ContinuousLinearMap.inr Λᵐᵒᵖ A C) e)
  let v := i.coprod j
  have hu : ∀ (x : A) (y : C) (b : B),
      u (tmul Λ (x, y) b) = (tmul Λ x b, tmul Λ y b) := fun _ _ _ ↦
    Prod.ext (map_tmul _ _ _ _) (map_tmul _ _ _ _)
  have hl : v.comp u = ContinuousAddMonoidHom.id _ := by
    apply addHom_ext
    rintro ⟨x, y⟩ b
    change v (u (tmul Λ (x, y) b)) = tmul Λ (x, y) b
    rw [hu]
    change i (tmul Λ x b) + j (tmul Λ y b) = _
    unfold i j
    rw [map_tmul, map_tmul]
    change tmul Λ (x, (0 : C)) b + tmul Λ ((0 : A), y) b = _
    rw [← add_tmul, Prod.mk_add_mk, add_zero, zero_add]
  have hi : u.comp i = (ContinuousAddMonoidHom.id _).prod 0 := by
    apply addHom_ext
    intro x b
    change u (i (tmul Λ x b)) = (tmul Λ x b, 0)
    unfold i
    rw [map_tmul]
    change u (tmul Λ (x, (0 : C)) b) = _
    rw [hu, zero_tmul]
  have hj : u.comp j = (0 : CompletedTensor Λ C B →ₜ+ CompletedTensor Λ A B).prod
      (ContinuousAddMonoidHom.id _) := by
    apply addHom_ext
    intro y b
    change u (j (tmul Λ y b)) = (0, tmul Λ y b)
    unfold j
    rw [map_tmul]
    change u (tmul Λ ((0 : A), y) b) = _
    rw [hu, zero_tmul]
  refine
    { toFun := u
      invFun := v
      left_inv := fun x ↦ DFunLike.congr_fun hl x
      right_inv := ?_
      map_add' := map_add u
      continuous_toFun := u.continuous
      continuous_invFun := v.continuous }
  rintro ⟨x, y⟩
  change u (i x + j y) = (x, y)
  have hx : u (i x) = (x, 0) := DFunLike.congr_fun hi x
  have hy : u (j y) = (0, y) := DFunLike.congr_fun hj y
  rw [map_add, hx, hy, Prod.mk_add_mk, add_zero, zero_add]

/-- The splitting on pure tensors. -/
theorem sumLeft_tmul (x : A) (y : C) (b : B) :
    sumLeft (tmul Λ (x, y) b) = (tmul Λ x b, tmul Λ y b) :=
  Prod.ext (map_tmul _ _ _ _) (map_tmul _ _ _ _)

end CompletedTensor

end CompletedGroupAlgebra
