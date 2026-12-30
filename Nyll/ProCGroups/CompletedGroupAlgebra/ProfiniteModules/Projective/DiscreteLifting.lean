/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProjectiveCriterion

/-!
# A profinite projective module lifts against discrete surjections

A map from a compact module to a discrete module has finite image. A finite
submodule containing preimages of these points gives a finite lifting
problem (Ribes–Zalesskii, Exercise 5.4.7(a)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]
variable [TopologicalSpace R] [CompactSpace R] [CompactSpace M] [DiscreteTopology A]
  [IsTopologicalAddGroup B] [DiscreteTopology B] [ContinuousSMul R B]

/-- A surjection onto a discrete target and a map from a compact source
can be restricted to a finite subdiagram containing the full image of
the map. -/
theorem exists_finite_submodule_covering (p : B →L[R] A) (hp : Function.Surjective p)
    (f : M →L[R] A) : ∃ D : Submodule R B, Finite D ∧
      ∀ x : M, f x ∈ LinearMap.range (p.comp D.subtypeL).toLinearMap := by
  obtain ⟨D, hd, hs⟩ := exists_finite_submodule_containing R
    ((isCompact_range f.continuous).finite_of_discrete.image (Function.surjInv hp))
  exact ⟨D, hd, fun x ↦ ⟨⟨_, hs ⟨f x, ⟨x, rfl⟩, rfl⟩⟩, Function.surjInv_eq hp _⟩⟩

variable [IsTopologicalAddGroup A] [ContinuousSMul R A]

/-- The finite lifting criterion suffices for lifting against arbitrary
discrete surjections. -/
theorem FiniteLifting.discrete (h : FiniteLifting.{w} R M) : HasModuleLifting R M A B := by
  intro p hp f
  obtain ⟨D, hd, hf⟩ := exists_finite_submodule_covering p hp f
  let q := p.comp D.subtypeL
  have hq : Function.Surjective q.rangeRestrict := by
    rintro ⟨_, y, rfl⟩
    exact ⟨y, rfl⟩
  have : Finite (LinearMap.range q.toLinearMap) := Finite.of_surjective _ hq
  obtain ⟨g, hg⟩ := h.lifting q.rangeRestrict hq (f.codRestrict _ hf)
  exact ⟨D.subtypeL.comp g, ContinuousLinearMap.ext fun x ↦
    congrArg Subtype.val (DFunLike.congr_fun hg x)⟩

/-- Every projective profinite module lifts against surjections of
discrete modules. -/
theorem ProfiniteProjective.discrete_lifting (h : ProfiniteProjective.{w} R M) :
    HasModuleLifting R M A B :=
  h.finite.discrete

end CompletedGroupAlgebra
