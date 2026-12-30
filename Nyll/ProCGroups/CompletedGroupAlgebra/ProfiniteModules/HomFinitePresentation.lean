/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomFiniteExhaustion
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenSubmoduleLimit

/-!
# A finite presentation of maps from discrete to profinite modules

Using finite submodules in the source and finite quotients in the target
realizes the whole compact-open Hom space as an inverse limit of finite
discrete groups.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R A A' : Type*} [Ring R] [AddCommGroup A] [Module R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [AddCommGroup A'] [Module R A'] [TopologicalSpace A']
  [IsTopologicalAddGroup A'] (B : Type*) [AddCommGroup B] [Module R B] [TopologicalSpace B]

/-- Transport the target of a compact-open Hom along a topological linear equivalence. -/
def postcompEquiv (e : A ≃L[R] A') : CompactOpenHom R B A ≃ₜ+ CompactOpenHom R B A' where
  toFun := postcomp B e.toContinuousLinearMap
  invFun := postcomp B e.symm.toContinuousLinearMap
  left_inv f := ext fun x ↦ e.symm_apply_apply (f x)
  right_inv f := ext fun x ↦ e.apply_symm_apply (f x)
  map_add' := map_add (postcomp B e.toContinuousLinearMap)
  continuous_toFun := (postcomp B e.toContinuousLinearMap).continuous
  continuous_invFun := (postcomp B e.symm.toContinuousLinearMap).continuous

variable (R A)

/-- The canonical diagram with entries Hom from a finite submodule of the source
to an open quotient of the target. -/
abbrev finiteHomSystem :=
  restrictionSystem (openSubmoduleSystem R A) (finitePieces R B) (monotone_finitePieces R B)

variable [CompactSpace A]

/-- Every stage of the canonical diagram is finite discrete. -/
theorem finiteHomSystem_finite_discrete
    (p : (ProfiniteModuleOpenSubmodule R A)ᵒᵈ × {C : Submodule R B // Finite C}) :
    Finite ((finiteHomSystem R A B).X p) ∧ DiscreteTopology ((finiteHomSystem R A B).X p) := by
  have : Finite p.2.val := p.2.property
  have := (openSubmoduleSystem_finite_discrete R A p.1).1
  have := (openSubmoduleSystem_finite_discrete R A p.1).2
  change Finite (CompactOpenHom R p.2.val ((openSubmoduleSystem R A).X p.1)) ∧ _
  exact ⟨Finite.of_injective DFunLike.coe (fun _ _ he ↦ ext (congrFun he)), inferInstance⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space A] [TotallyDisconnectedSpace A] [ContinuousSMul R A]
  [IsTopologicalAddGroup B] [DiscreteTopology B] [ContinuousSMul R B]

/-- The canonical topological presentation of the compact-open Hom from a discrete
module to a profinite module as a limit of finite discrete groups. -/
def finiteHomLimitEquiv :
    CompactOpenHom R B A ≃ₜ+ (finiteHomSystem R A B).inverseLimit :=
  (postcompEquiv B (openSubmoduleLimitEquiv R A)).trans
    (finitePiecesLimitEquiv R B (openSubmoduleSystem R A))

/-- Evaluation in the presentation is restriction followed by reduction. -/
theorem finiteHomLimitEquiv_apply (f : CompactOpenHom R B A)
    (i : (ProfiniteModuleOpenSubmodule R A)ᵒᵈ) (j : {C : Submodule R B // Finite C})
    (x : j.val) :
    (finiteHomLimitEquiv R A B f).val (i, j) x = (openSubmoduleFamily R A i).mkQ (f x.val) :=
  rfl

end CompactOpenHom

end CompletedGroupAlgebra
