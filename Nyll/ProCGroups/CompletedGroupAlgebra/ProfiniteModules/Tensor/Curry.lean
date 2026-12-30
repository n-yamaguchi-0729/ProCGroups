/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.HomSourceAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MiddleLinear

/-!
# Currying a homomorphism on the completed tensor product

A continuous linear map on the completed tensor product gives a
continuous family of homomorphisms on the first factor. This is the
inverse direction in Ribes–Zalesskii, Proposition 5.5.4(c).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [LocallyCompactSpace A] [LocallyCompactSpace B]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module Δ M] [IsTopologicalAddGroup M]

/-- Pure tensors with fixed second factor as a homomorphism for the
left action on the first factor. -/
def tmulRightLinear (b : B) : A →L[Δ] CompletedTensor Λ A B where
  toFun a := tmul Λ a b
  map_add' a a' := add_tmul Λ a a' b
  map_smul' r a := smul_tmul Λ r a b
  cont := (tmulRight Λ b).continuous

/-- Curry by restriction to pure tensors. -/
def curry (g : CompactOpenHom Δ (CompletedTensor Λ A B) M) :
    CompactOpenHom Λ B (CompactOpenHom Δ A M) :=
  ofMap {
    toFun b := ofMap (g.toMap.comp (tmulRightLinear b))
    map_add' b b' := CompactOpenHom.ext fun a ↦
      (congrArg g (tmul_add Λ a b b')).trans (map_add g _ _)
    map_smul' r b := CompactOpenHom.ext fun a ↦
      congrArg g (tmul_balance Λ r a b).symm
    cont := continuous_of_uncurry (g.continuous.comp ((continuous_tmul Λ).comp
      (continuous_snd.prodMk continuous_fst))) }

/-- Evaluating a curried homomorphism gives the value on a pure tensor. -/
theorem curry_apply (g : CompactOpenHom Δ (CompletedTensor Λ A B) M) (a : A) (b : B) :
    curry g b a = g (tmul Λ a b) := rfl

omit [LocallyCompactSpace B] [ContinuousConstSMul Δ A] in
/-- Every homomorphism into the iterated Hom space determines a
continuous middle-linear map. -/
theorem middleLinear_apply (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    MiddleLinear Λ (fun a b ↦ f b a) where
  continuous := continuous_eval.comp ((f.continuous.comp continuous_snd).prodMk continuous_fst)
  add_left _ _ _ := map_add _ _ _
  add_right a b b' := DFunLike.congr_fun (map_add f b b') a
  balance r a b := (DFunLike.congr_fun (map_smul f r b) a).symm

/-- The pointwise formula determines any inverse to currying. -/
theorem curry_eq_iff (g : CompactOpenHom Δ (CompletedTensor Λ A B) M)
    (f : CompactOpenHom Λ B (CompactOpenHom Δ A M)) :
    curry g = f ↔ ∀ a b, g (tmul Λ a b) = f b a :=
  ⟨fun he a b ↦ DFunLike.congr_fun (DFunLike.congr_fun he b) a,
    fun h ↦ CompactOpenHom.ext fun b ↦ CompactOpenHom.ext fun a ↦ h a b⟩

end CompletedTensor

end CompletedGroupAlgebra
