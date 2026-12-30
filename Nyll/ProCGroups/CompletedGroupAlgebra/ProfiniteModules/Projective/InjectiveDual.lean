/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProjectiveCriterion

/-!
# The dual of a discrete injective module

A discrete module is injective precisely when its right character module
is projective. The argument handles arbitrary noncommutative coefficient
rings and independent universes for the lifting and extension problems.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open OppositeDual

universe v w

variable {R Q : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup Q]
  [TopologicalSpace Q] [CompactSpace R]

/-- The left character module of a projective profinite right module
is injective. -/
theorem ProfiniteProjective.oppositeDual_injective [Module Rᵐᵒᵖ Q]
    [LocallyCompactSpace Q] [ContinuousConstSMul Rᵐᵒᵖ Q]
    (h : ProfiniteProjective.{v} Rᵐᵒᵖ Q) : DiscreteInjective.{w} R (OppositeDual Q) := by
  apply (discreteInjective_iff_finiteExtension.{w, w}).mpr
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply HasModuleLifting.oppositeDual_extension
  exact h.finite.lifting

variable [Module R Q] [DiscreteTopology Q] [ContinuousSMul R Q]

/-- Injectivity gives the lifting property on the dual for finite diagrams. -/
theorem DiscreteInjective.dual_finiteLifting
    (h : DiscreteInjective.{v} R Q) : FiniteLifting.{w} Rᵐᵒᵖ (ModuleDual Q) := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp f
  let e := leftDiscreteEquiv R Q
  let d := rightDiscreteEquiv R B
  have hi : Function.Injective (OppositeDual.map p) :=
    (ModuleDual.discrete_map_injective_iff p).mpr hp
  obtain ⟨g, hg⟩ := h.extension (OppositeDual.map p) hi
    (e.symm.toContinuousLinearMap.comp (OppositeDual.map f))
  let u := d.symm.toContinuousLinearMap.comp (ModuleDual.map g)
  refine ⟨u, ContinuousLinearMap.ext fun χ ↦ (rightDiscreteEquiv R A).injective ?_⟩
  apply ModuleDual.ext
  intro ψ
  have hu : d (u χ) = ModuleDual.map g χ := d.apply_symm_apply _
  have he : e (g (OppositeDual.map p ψ)) = OppositeDual.map f ψ :=
    (congrArg e (DFunLike.congr_fun hg ψ)).trans (e.apply_symm_apply _)
  exact (congrArg (fun ξ ↦ ModuleDual.eval ξ (OppositeDual.map p ψ)) hu).trans
    (congrArg (fun ξ ↦ OppositeDual.eval ξ χ) he)

/-- The character module of an injective discrete module is projective. -/
theorem DiscreteInjective.dual_projective (h : DiscreteInjective.{v} R Q) :
    ProfiniteProjective.{w} Rᵐᵒᵖ (ModuleDual Q) := by
  have := ModuleDual.totallyDisconnectedSpace R Q
  exact (h.dual_finiteLifting : FiniteLifting.{w} Rᵐᵒᵖ (ModuleDual Q)).projective

/-- Projectivity of the dual implies injectivity of the original module. -/
theorem ProfiniteProjective.injective_of_dual (h : ProfiniteProjective.{v} Rᵐᵒᵖ (ModuleDual Q)) :
    DiscreteInjective.{w} R Q := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _
  apply HasModuleLifting.discrete_extension
  have := ModuleDual.totallyDisconnectedSpace R Q
  have := ModuleDual.totallyDisconnectedSpace R A
  have := ModuleDual.totallyDisconnectedSpace R B
  exact h.lifting

/-- Injectivity and projectivity correspond under duality
(Ribes–Zalesskii, §5.4). -/
theorem discreteInjective_iff_dual_projective :
    DiscreteInjective.{v} R Q ↔ ProfiniteProjective.{w} Rᵐᵒᵖ (ModuleDual Q) :=
  ⟨fun h ↦ h.dual_projective, fun h ↦ h.injective_of_dual⟩

end CompletedGroupAlgebra
