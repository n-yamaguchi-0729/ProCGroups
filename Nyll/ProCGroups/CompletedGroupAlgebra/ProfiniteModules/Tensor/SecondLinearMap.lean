/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SecondAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map

/-!
# Linearity for an action on the second factor

Tensor maps between bimodules preserve the action coming from the
second factor. This also applies when the second factor has a right
action, by using the corresponding opposite ring.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

attribute [local instance] SecondAction.module SecondAction.continuousConstSMul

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
variable {Δ : Type*} [Ring Δ] [Module Δ B] [SMulCommClass Δ Λ B]
  [ContinuousConstSMul Δ B]
variable [Module Δ D] [SMulCommClass Δ Λ D] [ContinuousConstSMul Δ D]

variable (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)
variable (hg : ∀ (r : Δ) b, g (r • b) = r • g b)

include hg in
/-- The induced map preserves the scalar action from the second factor. -/
theorem map_smul_second (r : Δ) (t : CompletedTensor Λ A B) :
    map f g (r • t) = r • map f g t := by
  let u := (map f g).comp
    ⟨DistribSMul.toAddMonoidHom (CompletedTensor Λ A B) r, continuous_const_smul r⟩
  let v := (show CompletedTensor Λ C D →ₜ+ CompletedTensor Λ C D from
    ⟨DistribSMul.toAddMonoidHom _ r, continuous_const_smul r⟩).comp (map f g)
  suffices u = v from DFunLike.congr_fun this t
  apply addHom_ext
  intro a b
  change map f g (r • tmul Λ a b) = r • map f g (tmul Λ a b)
  rw [← SecondAction.tmul_smul, map_tmul, hg, SecondAction.tmul_smul, map_tmul]

/-- The linear map on tensors for an additional scalar action on the
second modules. -/
def mapSecondLinear : CompletedTensor Λ A B →L[Δ] CompletedTensor Λ C D where
  toFun := map f g
  map_add' := map_add (map f g)
  map_smul' := map_smul_second f g hg
  cont := (map f g).continuous

/-- Action on pure tensors. -/
theorem mapSecondLinear_tmul (a : A) (b : B) :
    mapSecondLinear f g hg (tmul Λ a b) = tmul Λ (f a) (g b) :=
  map_tmul f g a b

end CompletedTensor

end CompletedGroupAlgebra
