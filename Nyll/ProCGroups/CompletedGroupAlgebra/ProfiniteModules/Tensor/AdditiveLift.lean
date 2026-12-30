/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.PureGeneration
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MiddleLinear

/-!
# The universal property over profinite abelian groups

Use bidual evaluation to construct the canonical continuous additive map
out of a completed tensor product. This gives the middle-linear universal
property before imposing linearity over a further coefficient ring
(Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace MiddleLinear

open CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
variable {f : A → B → M}

/-- The underlying additive bidual isomorphism of a profinite module. -/
def evaluationEquiv (R : Type*) [Ring R] [Module R M] [ContinuousConstSMul R M] :
    M ≃ₜ+ OppositeDual (ModuleDual M) :=
  let e := OppositeDual.leftProfiniteEquiv R M
  ⟨e.toLinearEquiv.toAddEquiv, e.continuous, e.symm.continuous⟩

/-- Dualize pullback along the pairing, then invert bidual evaluation. -/
def lift (h : MiddleLinear Λ f) : CompletedTensor Λ A B →ₜ+ M :=
  let p : ModuleDual M →L[ℤ] BalancedDual Λ A B :=
    ⟨h.pullHom.toAddMonoidHom.toIntLinearMap, h.pullHom.continuous⟩
  let e := evaluationEquiv (M := M) ℤ
  { toFun t := e.symm (ModuleDual.map p t.toDual)
    map_zero' := (congrArg e.symm (map_zero (ModuleDual.map p))).trans (map_zero e.symm)
    map_add' s t := (congrArg e.symm (map_add (ModuleDual.map p) s.toDual t.toDual)).trans
      (map_add e.symm _ _)
    continuous_toFun := e.symm.continuous.comp (ModuleDual.map p).continuous }

omit [T2Space A] [TotallyDisconnectedSpace A] [T2Space M] in
/-- The additive map lifts the specified pairing. -/
theorem lift_tmul (h : MiddleLinear Λ f) (a : A) (b : B) :
    h.lift (tmul Λ a b) = f a b :=
  (evaluationEquiv (M := M) ℤ).symm_apply_apply (f a b)

/-- Uniqueness of the additive lift. -/
theorem eq_lift (h : MiddleLinear Λ f) (g : CompletedTensor Λ A B →ₜ+ M)
    (hg : ∀ a b, g (tmul Λ a b) = f a b) : g = h.lift :=
  addHom_ext fun a b ↦ (hg a b).trans (h.lift_tmul a b).symm

/-- A continuous middle-linear map into any profinite abelian group lifts
uniquely to a continuous homomorphism on the completed tensor product. -/
theorem existsUnique_lift (h : MiddleLinear Λ f) :
    ∃! g : CompletedTensor Λ A B →ₜ+ M, ∀ a b, g (tmul Λ a b) = f a b :=
  ⟨h.lift, h.lift_tmul, h.eq_lift⟩

end MiddleLinear

end CompletedGroupAlgebra
