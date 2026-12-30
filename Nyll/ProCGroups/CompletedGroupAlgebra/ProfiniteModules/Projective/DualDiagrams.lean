/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.CharacterTransposition
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.DiscreteCriterion

/-!
# Lifting and extension by duality

Transposition and biduality reverse the two diagram problems for
profinite and discrete modules. No restriction on the universes of the
three objects is imposed.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open OppositeDual

section Transpose

variable {R A P : Type*} [Ring R]
  [AddCommGroup A] [Module Rᵐᵒᵖ A] [TopologicalSpace A] [ContinuousConstSMul Rᵐᵒᵖ A]
  [AddCommGroup P] [Module R P] [TopologicalSpace P] [ContinuousConstSMul R P]
  [DiscreteTopology A] [LocallyCompactSpace P]
variable {B : Type*} [AddCommGroup B] [Module Rᵐᵒᵖ B] [TopologicalSpace B]
  [ContinuousConstSMul Rᵐᵒᵖ B] [DiscreteTopology B]

/-- Lifting maps from a left module yields extensions into its right dual. -/
theorem HasModuleLifting.dual_extension
    (h : HasModuleLifting R P (OppositeDual A) (OppositeDual B)) :
    HasModuleExtension Rᵐᵒᵖ (ModuleDual P) A B := by
  intro i hi f
  obtain ⟨g, hg⟩ := h (OppositeDual.map i) ((map_surjective_iff i).mpr hi) (cotranspose f)
  refine ⟨transpose g, ?_⟩
  rw [← transpose_comp_map, hg]
  exact ContinuousLinearMap.ext fun _ ↦ ModuleDual.ext fun _ ↦ rfl

end Transpose

section Reverse

variable {R Q : Type*} [Ring R] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
  [TopologicalSpace Q] [LocallyCompactSpace Q] [ContinuousConstSMul Rᵐᵒᵖ Q]
  {A B : Type*} [AddCommGroup A] [Module R A] [TopologicalSpace A]
  [ContinuousConstSMul R A] [DiscreteTopology A] [AddCommGroup B]
  [Module R B] [TopologicalSpace B] [ContinuousConstSMul R B] [DiscreteTopology B]

/-- Lifting maps from a right module yields extensions into its left dual. -/
theorem HasModuleLifting.oppositeDual_extension
    (h : HasModuleLifting Rᵐᵒᵖ Q (ModuleDual A) (ModuleDual B)) :
    HasModuleExtension R (OppositeDual Q) A B := by
  intro i hi f
  obtain ⟨g, hg⟩ := h (ModuleDual.map i)
    ((ModuleDual.discrete_map_surjective_iff i).mpr hi) (transpose f)
  refine ⟨cotranspose g, ?_⟩
  rw [← cotranspose_comp_map, hg]
  exact ContinuousLinearMap.ext fun _ ↦ OppositeDual.ext fun _ ↦ rfl

end Reverse

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]

/-- Extending maps between the duals of profinite modules solves the original
lifting problem. -/
theorem HasModuleExtension.profinite_lifting [ContinuousConstSMul R M] [IsTopologicalAddGroup M]
    [CompactSpace M] [TotallyDisconnectedSpace M]
    [ContinuousConstSMul R A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [ContinuousConstSMul R B] [IsTopologicalAddGroup B]
    [CompactSpace B] [TotallyDisconnectedSpace B]
    (h : HasModuleExtension Rᵐᵒᵖ (ModuleDual M) (ModuleDual A) (ModuleDual B)) :
    HasModuleLifting R M A B := by
  intro p hp f
  obtain ⟨g, hg⟩ := h (ModuleDual.map p)
    ((ModuleDual.profinite_map_injective_iff p).mpr hp) (ModuleDual.map f)
  obtain ⟨u, hu⟩ := (ModuleDual.profiniteHomEquiv (R := R) (M := M) (N := B)).surjective g
  refine ⟨u, (ModuleDual.profiniteHomEquiv (R := R) (M := M) (N := A)).injective ?_⟩
  change ModuleDual.map (p.comp u) = ModuleDual.map f
  change ModuleDual.map u = g at hu
  rw [ModuleDual.map_comp, hu, hg]

/-- Lifting between the duals of discrete modules solves the original extension
problem. -/
theorem HasModuleLifting.discrete_extension [TopologicalSpace R] [CompactSpace R]
    [ContinuousSMul R M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [ContinuousSMul R A] [DiscreteTopology A] [ContinuousSMul R B] [DiscreteTopology B]
    (h : HasModuleLifting Rᵐᵒᵖ (ModuleDual M) (ModuleDual A) (ModuleDual B)) :
    HasModuleExtension R M A B := by
  intro i hi f
  obtain ⟨g, hg⟩ := h (ModuleDual.map i)
    ((ModuleDual.discrete_map_surjective_iff i).mpr hi) (ModuleDual.map f)
  obtain ⟨u, hu⟩ := (ModuleDual.discreteHomEquiv (R := R) (M := B) (N := M)).surjective g
  refine ⟨u, (ModuleDual.discreteHomEquiv (R := R) (M := A) (N := M)).injective ?_⟩
  change ModuleDual.map (u.comp i) = ModuleDual.map f
  change ModuleDual.map u = g at hu
  rw [ModuleDual.map_comp, hu, hg]

end CompletedGroupAlgebra
