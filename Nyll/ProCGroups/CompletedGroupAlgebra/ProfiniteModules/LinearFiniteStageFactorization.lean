/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseSystem
public import Nyll.ProCGroups.InverseSystems.FiniteStageFactorization
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Linear factorization at a single stage

A homomorphism from a surjective inverse system of profinite modules to
any discrete module factors through one stage. Surjectivity makes the
factorization linear over the coefficient ring.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R I : Type*} [Ring R] [Preorder I] [IsDirectedOrder I] [Nonempty I]
  (S : InverseSystem (I := I)) [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module R (S.X i)] [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]
  [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  (hs : ∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h))

variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]

include hs in
/-- A continuous linear map into a finite discrete module descends to a
continuous linear map at one stage. -/
theorem exists_finite_stage_factor [Finite N] (f : S.inverseLimit →L[R] N) :
    ∃ i, ∃ u : S.X i →L[R] N, ∀ x, u (S.projection i x) = f x := by
  obtain ⟨i, v, hv, he⟩ := S.factors_through_projection_finite_addMonoidHom
    (fun i j ↦ exists_ge_ge i j) f.toLinearMap.toAddMonoidHom f.continuous
  have h (x : S.inverseLimit) : v (S.projection i x) = f x := (congrFun he x).symm
  have hm (r : R) (x : S.X i) : v (r • x) = r • v x := by
    obtain ⟨y, rfl⟩ := S.surjective_π (fun i j ↦ exists_ge_ge i j) hs i x
    rw [← projection_smul_of_isModuleSystem, h, h, map_smul]
  exact ⟨i, { toFun := v, map_add' := map_add v, map_smul' := hm, cont := hv }, h⟩

include hs in
/-- Factoring into the finite image allows any discrete target module. -/
theorem exists_stage_factor (f : S.inverseLimit →L[R] N) :
    ∃ i, ∃ u : S.X i →L[R] N, ∀ x, u (S.projection i x) = f x := by
  have : Finite (LinearMap.range f.toLinearMap) :=
    (isCompact_range f.continuous).finite_of_discrete
  obtain ⟨i, u, hu⟩ := exists_finite_stage_factor S hs f.rangeRestrict
  exact ⟨i, (LinearMap.range f.toLinearMap).subtypeL.comp u,
    fun x ↦ congrArg Subtype.val (hu x)⟩

end CompactOpenHom

end CompletedGroupAlgebra
