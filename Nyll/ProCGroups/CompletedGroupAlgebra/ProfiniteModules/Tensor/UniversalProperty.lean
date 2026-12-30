/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.CoefficientExtension

/-!
# Universal middle-linear pairings

The opening definition of Ribes–Zalesskii, §5.5 asks for a unique
coefficient-linear lift of *every* continuous biadditive balanced
pairing. For the profinite integers this is automatic. For a general
coefficient ring we also represent that literal universal property by
extending the scalars of the underlying additive tensor product.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace MiddleLinear

open CompletedTensor ProCGroups.Completion

universe w

variable {R : Type*} [Ring R] [TopologicalSpace R]
variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [Module R T]

variable (R Λ) in
/-- The universal property for arbitrary middle-linear maps to profinite
modules in a chosen universe. -/
def IsUniversal (p : A → B → T) : Prop :=
  MiddleLinear Λ p ∧
    ∀ {M : Type w} [AddCommGroup M] [TopologicalSpace M] [Module R M]
      [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
      [ContinuousSMul R M] {f : A → B → M}, MiddleLinear Λ f →
      ∃! g : T →L[R] M, ∀ a b, g (p a b) = f a b

variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- Every continuous middle-linear map into a profinite module over the
profinite integers lifts uniquely and linearly. -/
theorem isUniversal_profiniteInteger
    [Module ProfiniteInteger (CompletedTensor Λ A B)]
    [ContinuousSMul ProfiniteInteger (CompletedTensor Λ A B)] :
    IsUniversal.{w} ProfiniteInteger Λ (tmul Λ (A := A) (B := B)) := by
  refine ⟨middleLinear_tmul, ?_⟩
  intro M _ _ _ _ _ _ _ _ f h
  exact ⟨IntegerAction.toLinearMap h.lift, h.lift_tmul,
    fun _ hg ↦ linearMap_ext fun a b ↦ (hg a b).trans (h.lift_tmul a b).symm⟩

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]

variable (R Λ) in
/-- The pure tensor map with additive scalars extended to the specified
coefficient ring. -/
def coefficientPairing (a : A) (b : B) :
    CoefficientExtension.On R (CompletedTensor Λ A B) :=
  CoefficientExtension.unit R (tmul Λ a b)

variable (R Λ) in
/-- Existence for the literal universal property in Ribes–Zalesskii,
§5.5, with no compatibility condition on the target scalars. -/
theorem isUniversal_coefficientPairing :
    IsUniversal.{w} R Λ (coefficientPairing R Λ (A := A) (B := B)) := by
  refine ⟨middleLinear_tmul.comp (CoefficientExtension.unit R), ?_⟩
  intro M _ _ _ _ _ _ _ _ f h
  let g := CoefficientExtension.lift R h.lift
  have hg : ∀ a b, g (coefficientPairing R Λ a b) = f a b := fun a b ↦
    (CoefficientExtension.lift_unit R h.lift _).trans (h.lift_tmul a b)
  refine ⟨g, hg, ?_⟩
  intro k hk
  let v : CompletedTensor Λ A B →ₜ+ M :=
    (show CoefficientExtension.On R (CompletedTensor Λ A B) →ₜ+ M from
      ⟨k.toLinearMap.toAddMonoidHom, k.continuous⟩).comp (CoefficientExtension.unit R)
  have he : v = h.lift := h.eq_lift v hk
  exact CoefficientExtension.ext fun t ↦
    (DFunLike.congr_fun he t).trans (CoefficientExtension.lift_unit R h.lift t).symm

end MiddleLinear

end CompletedGroupAlgebra
