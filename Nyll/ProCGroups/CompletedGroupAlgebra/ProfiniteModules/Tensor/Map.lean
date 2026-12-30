/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearLift

/-!
# Functoriality of completed tensor products

Continuous linear homomorphisms of right and left modules induce a
continuous homomorphism of the completed tensor products. We record
composition in both variables simultaneously (Ribes–Zalesskii,
Proposition 5.5.3(a,f)).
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
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]

variable (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)

omit [ContinuousConstSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
  [TotallyDisconnectedSpace A] [T2Space C] [TotallyDisconnectedSpace C] [CompactSpace B]
  [T2Space B] in
/-- Applying a pair of linear maps before forming a pure tensor gives a
middle-linear map. -/
theorem middleLinear_map : MiddleLinear Λ (fun a b ↦ tmul Λ (f a) (g b)) where
  continuous := (continuous_tmul Λ).comp
    ((f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd))
  add_left a a' b := by rw [map_add, add_tmul]
  add_right a b b' := by rw [map_add, tmul_add]
  balance r a b := by rw [map_smul, tmul_balance, map_smul]

/-- The map induced on completed tensor products. -/
def map : CompletedTensor Λ A B →ₜ+ CompletedTensor Λ C D :=
  (middleLinear_map f g).lift

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The induced homomorphism acts componentwise on pure tensors. -/
theorem map_tmul (a : A) (b : B) :
    map f g (tmul Λ a b) = tmul Λ (f a) (g b) :=
  (middleLinear_map f g).lift_tmul a b

/-- The identity maps induce the identity. -/
theorem map_id :
    map (ContinuousLinearMap.id Λᵐᵒᵖ A) (ContinuousLinearMap.id Λ B) =
      ContinuousAddMonoidHom.id (CompletedTensor Λ A B) :=
  addHom_ext fun a b ↦ map_tmul _ _ a b

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module Λᵐᵒᵖ E]
variable [ContinuousConstSMul Λᵐᵒᵖ E] [IsTopologicalAddGroup E] [CompactSpace E]
variable [T2Space E] [TotallyDisconnectedSpace E]
variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module Λ F]
variable [CompactSpace F] [T2Space F]

/-- Simultaneous composition in the two arguments. -/
theorem map_comp (f' : C →L[Λᵐᵒᵖ] E) (g' : D →L[Λ] F) :
    map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g) := by
  apply addHom_ext
  intro a b
  change _ = map f' g' (map f g (tmul Λ a b))
  rw [map_tmul, map_tmul, map_tmul]
  rfl

/-- Simultaneous composition on a single tensor. -/
theorem map_map (f' : C →L[Λᵐᵒᵖ] E) (g' : D →L[Λ] F) (t : CompletedTensor Λ A B) :
    map f' g' (map f g t) = map (f'.comp f) (g'.comp g) t :=
  DFunLike.congr_fun (map_comp f g f' g').symm t

end CompletedTensor

end CompletedGroupAlgebra
