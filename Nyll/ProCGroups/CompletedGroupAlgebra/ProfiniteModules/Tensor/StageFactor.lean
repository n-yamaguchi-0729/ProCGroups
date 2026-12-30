/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearityLocus

/-!
# Linear factorization without surjective transition maps

A map from an inverse limit of profinite modules to a discrete module
descends to one stage. Additivity descends first. Moving to a later
stage imposes every scalar identity simultaneously by compactness of
the coefficient ring (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R : Type*} [Ring R] [TopologicalSpace R] [CompactSpace R]
variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module R (S.X i)] [IsModuleSystem R S]
  [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, CompactSpace (S.X i)]
  [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, ContinuousSMul R (S.X i)]
variable [IsDirectedOrder I] [Nonempty I]
variable {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [Module R N] [ContinuousSMul R N]

/-- Factor through a stage with finite target. The transition maps of
the system may fail to be surjective. -/
theorem factor_finite [Finite N] (f : S.inverseLimit →L[R] N) :
    ∃ i, ∃ g : S.X i →L[R] N, ∀ x, g (S.projection i x) = f x := by
  obtain ⟨i, g, hcont, hfac⟩ := S.factors_through_projection_finite_addMonoidHom
    (fun i j ↦ exists_ge_ge i j) f.toLinearMap.toAddMonoidHom f.continuous
  have hg (x : S.inverseLimit) : g (S.projection i x) = f x := (congrFun hfac x).symm
  have hs : Set.range (S.projection i) ⊆ {x | ∀ r : R, g (r • x) = r • g x} := by
    rintro _ ⟨x, rfl⟩ r
    rw [← projection_smul_of_isModuleSystem, hg, hg, map_smul]
  obtain ⟨j, hij, he⟩ := eventually_range_subset S (isOpen_linear_locus hcont) hs
  let u := transitionLinear R S hij
  let v : S.X j →L[R] N :=
    { toFun y := g (u y)
      map_add' y z := (congrArg g (map_add u y z)).trans (map_add g _ _)
      map_smul' r y := (congrArg g (map_smul u r y)).trans (he ⟨y, rfl⟩ r)
      cont := hcont.comp u.continuous }
  exact ⟨j, v, fun x ↦ (congrArg g (S.projection_compatible x i j hij)).trans (hg x)⟩

/-- The finite image reduction gives factorization for any discrete
target module. -/
theorem factor_discrete (f : S.inverseLimit →L[R] N) :
    ∃ i, ∃ g : S.X i →L[R] N, ∀ x, g (S.projection i x) = f x := by
  have : Finite (LinearMap.range f.toLinearMap) :=
    (isCompact_range f.continuous).finite_of_discrete
  obtain ⟨i, g, hg⟩ := factor_finite S f.rangeRestrict
  exact ⟨i, (LinearMap.range f.toLinearMap).subtypeL.comp g,
    fun x ↦ congrArg Subtype.val (hg x)⟩

end TensorLimit

end CompletedGroupAlgebra
