/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleBidual

/-!
# Duality on continuous module homomorphisms

A continuous right-linear map between duals is the transpose of a unique continuous
left-linear map. The proof uses only biduality of the target and evaluation in the
source. This gives the fully faithful part of the duality in Ribes–Zalesskii, §5.1.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDual

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [TopologicalSpace M] [TopologicalSpace N] [Module R M] [Module R N]

section

variable [ContinuousConstSMul R M] [ContinuousConstSMul R N] [IsTopologicalAddGroup N]

/-- Transposition as an additive equivalence for modules identified with
their biduals by the evaluation pairing. -/
def homEquivOfEvaluation (e : M ≃L[R] ModuleBidual M) (d : N ≃L[R] ModuleBidual N)
    (he : ∀ x χ, (e x).eval χ = χ.eval x) (hd : ∀ y ψ, (d y).eval ψ = ψ.eval y) :
    (M →L[R] N) ≃+ (ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) where
  toFun := map
  invFun g := d.symm.toContinuousLinearMap.comp
    ((ModuleBidual.transpose g).comp e.toContinuousLinearMap)
  left_inv f := by
    apply ContinuousLinearMap.ext
    intro x
    change d.symm (ModuleBidual.map f (e x)) = f x
    apply d.injective
    rw [d.apply_symm_apply]
    apply ModuleBidual.ext
    intro ψ
    rw [ModuleBidual.map_eval, he, hd, map_eval]
  right_inv g := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply ext
    intro x
    change ψ.eval (d.symm (ModuleBidual.transpose g (e x))) = (g ψ).eval x
    rw [← hd, d.apply_symm_apply]
    exact he x (g ψ)
  map_add' := map_add

/-- Continuous maps between profinite modules are dual to continuous maps of the
corresponding discrete right modules in the reverse direction. -/
def profiniteHomEquiv [IsTopologicalAddGroup M] [CompactSpace M] [TotallyDisconnectedSpace M]
    [CompactSpace N] [TotallyDisconnectedSpace N] :
    (M →L[R] N) ≃+ (ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) :=
  homEquivOfEvaluation (ModuleBidual.profiniteEquiv R M) (ModuleBidual.profiniteEquiv R N)
    (ModuleBidual.profiniteEquiv_eval R M) (ModuleBidual.profiniteEquiv_eval R N)

end

variable [TopologicalSpace R] [CompactSpace R] [ContinuousSMul R M] [ContinuousSMul R N]

/-- Continuous maps between discrete modules are dual to continuous maps of the
corresponding profinite right modules in the reverse direction. -/
def discreteHomEquiv [DiscreteTopology M] [DiscreteTopology N] :
    (M →L[R] N) ≃+ (ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) :=
  homEquivOfEvaluation (ModuleBidual.discreteEquiv R M) (ModuleBidual.discreteEquiv R N)
    (ModuleBidual.discreteEquiv_eval R M) (ModuleBidual.discreteEquiv_eval R N)

/-- The same transposition also describes maps from compact to discrete modules. -/
def profiniteDiscreteHomEquiv [IsTopologicalAddGroup M] [CompactSpace M]
    [TotallyDisconnectedSpace M] [DiscreteTopology N] :
    (M →L[R] N) ≃+ (ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) :=
  homEquivOfEvaluation (ModuleBidual.profiniteEquiv R M) (ModuleBidual.discreteEquiv R N)
    (ModuleBidual.profiniteEquiv_eval R M) (ModuleBidual.discreteEquiv_eval R N)

/-- Transposition for a discrete source and a profinite target. -/
def discreteProfiniteHomEquiv [DiscreteTopology M] [IsTopologicalAddGroup N]
    [CompactSpace N] [TotallyDisconnectedSpace N] :
    (M →L[R] N) ≃+ (ModuleDual N →L[Rᵐᵒᵖ] ModuleDual M) :=
  homEquivOfEvaluation (ModuleBidual.discreteEquiv R M) (ModuleBidual.profiniteEquiv R N)
    (ModuleBidual.discreteEquiv_eval R M) (ModuleBidual.profiniteEquiv_eval R N)

end ModuleDual

end CompletedGroupAlgebra
