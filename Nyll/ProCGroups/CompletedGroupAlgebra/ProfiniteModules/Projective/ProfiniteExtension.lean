/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.DiscreteLifting
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.InjectiveDual

/-!
# A discrete injective module extends maps between profinite modules

Dualize the embedding of compact modules and lift through the resulting
discrete surjection. Evaluation converts this lifting into the required
continuous extension (Ribes–Zalesskii, Exercise 5.4.7(b)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]
variable [TopologicalSpace R] [CompactSpace R] [DiscreteTopology M] [ContinuousSMul R M]
variable [CompactSpace A] [T2Space A] [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A]
  [ContinuousSMul R A] [CompactSpace B] [T2Space B] [IsTopologicalAddGroup B]
  [TotallyDisconnectedSpace B] [ContinuousSMul R B]

/-- Lifting between the duals of profinite modules gives extensions into
a discrete module. -/
theorem HasModuleLifting.profinite_extension
    (h : HasModuleLifting Rᵐᵒᵖ (ModuleDual M) (ModuleDual A) (ModuleDual B)) :
    HasModuleExtension R M A B := by
  intro i hi f
  obtain ⟨g, hg⟩ := h (ModuleDual.map i)
    ((ModuleDual.profinite_map_surjective_iff i).mpr hi) (ModuleDual.map f)
  let e := OppositeDual.leftDiscreteEquiv R M
  let u := (OppositeDual.map g).comp (OppositeDual.leftEvaluation R B)
  refine ⟨e.symm.toContinuousLinearMap.comp u, ContinuousLinearMap.ext fun x ↦ ?_⟩
  apply e.injective
  refine (e.apply_symm_apply (u (i x))).trans ?_
  apply OppositeDual.ext
  intro χ
  exact congrArg (fun ξ ↦ ModuleDual.eval ξ x) (DFunLike.congr_fun hg χ)

/-- Every discrete injective module extends maps continuously across
injections of profinite modules. -/
theorem DiscreteInjective.profinite_extension (h : DiscreteInjective.{w} R M) :
    HasModuleExtension R M A B := by
  apply HasModuleLifting.profinite_extension
  exact (h.dual_projective : ProfiniteProjective.{w} Rᵐᵒᵖ (ModuleDual M)).discrete_lifting

end CompletedGroupAlgebra
