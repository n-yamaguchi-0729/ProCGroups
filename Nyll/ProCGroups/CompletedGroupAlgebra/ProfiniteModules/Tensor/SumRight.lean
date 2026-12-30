/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MapAdditivity

/-!
# Binary direct sums in the second factor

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
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]

/-- The additive splitting over a binary direct sum in the second
variable, induced by the projections. -/
def sumRight : CompletedTensor Λ A (B × D) ≃ₜ+ CompletedTensor Λ A B × CompletedTensor Λ A D := by
  let e := ContinuousLinearMap.id Λᵐᵒᵖ A
  let u := (map e (ContinuousLinearMap.fst Λ B D)).prod
    (map e (ContinuousLinearMap.snd Λ B D))
  let i := (map e (ContinuousLinearMap.inl Λ B D))
  let j := (map e (ContinuousLinearMap.inr Λ B D))
  let v := i.coprod j
  have hu : ∀ (a : A) (x : B) (y : D),
      u (tmul Λ a (x, y)) = (tmul Λ a x, tmul Λ a y) := fun _ _ _ ↦
    Prod.ext (map_tmul _ _ _ _) (map_tmul _ _ _ _)
  have hl : v.comp u = ContinuousAddMonoidHom.id _ := by
    apply addHom_ext
    rintro a ⟨x, y⟩
    change v (u (tmul Λ a (x, y))) = tmul Λ a (x, y)
    rw [hu]
    change i (tmul Λ a x) + j (tmul Λ a y) = _
    unfold i j
    rw [map_tmul, map_tmul]
    change tmul Λ a (x, (0 : D)) + tmul Λ a ((0 : B), y) = _
    rw [← tmul_add, Prod.mk_add_mk, add_zero, zero_add]
  have hi : u.comp i = (ContinuousAddMonoidHom.id _).prod 0 := by
    apply addHom_ext
    intro a x
    change u (i (tmul Λ a x)) = (tmul Λ a x, 0)
    unfold i
    rw [map_tmul]
    change u (tmul Λ a (x, (0 : D))) = _
    rw [hu, tmul_zero]
  have hj : u.comp j = (0 : CompletedTensor Λ A D →ₜ+ CompletedTensor Λ A B).prod
      (ContinuousAddMonoidHom.id _) := by
    apply addHom_ext
    intro a y
    change u (j (tmul Λ a y)) = (0, tmul Λ a y)
    unfold j
    rw [map_tmul]
    change u (tmul Λ a ((0 : B), y)) = _
    rw [hu, tmul_zero]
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
theorem sumRight_tmul (a : A) (x : B) (y : D) :
    sumRight (tmul Λ a (x, y)) = (tmul Λ a x, tmul Λ a y) :=
  Prod.ext (map_tmul _ _ _ _) (map_tmul _ _ _ _)

end CompletedTensor

end CompletedGroupAlgebra
