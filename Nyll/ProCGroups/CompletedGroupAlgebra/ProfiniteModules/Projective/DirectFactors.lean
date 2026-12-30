/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProjectiveCriterion

/-!
# Direct factors of topological modules

A continuous linear retraction gives a direct factor, with the closed
kernel as complement. Both projectivity and injectivity descend to factors.
The converse constructions split a surjection onto a projective module
or an injection of an injective module.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w

/-- The ambient module is isomorphic to the product of the first module
with a closed submodule. -/
def IsModuleFactor (R M N : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [AddCommGroup N] [Module R N] [TopologicalSpace N] : Prop :=
  ∃ K : Submodule R N, IsClosed (K : Set N) ∧ Nonempty (N ≃L[R] M × K)

variable {R M : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- A direct factor is a retract in the category of topological modules. -/
theorem IsModuleFactor.retract (h : IsModuleFactor R M N) :
    ∃ i : M →L[R] N, ∃ p : N →L[R] M, Function.LeftInverse p i := by
  obtain ⟨K, _, ⟨e⟩⟩ := h
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl R M K),
    (ContinuousLinearMap.fst R M K).comp e.toContinuousLinearMap, fun x ↦ ?_⟩
  exact congrArg Prod.fst (e.apply_symm_apply (x, 0))

/-- A continuous linear retraction exhibits a direct factor, with closed
kernel as complement. -/
theorem IsModuleFactor.of_retract [IsTopologicalAddGroup N] [T1Space M]
    (i : M →L[R] N) (p : N →L[R] M) (h : Function.LeftInverse p i) :
    IsModuleFactor R M N :=
  ⟨_, p.isClosed_ker, ⟨ContinuousLinearEquiv.equivOfRightInverse p i h⟩⟩

variable [TopologicalSpace R]

/-- Projectivity passes to any direct factor. -/
theorem IsModuleFactor.projective (h : IsModuleFactor R M N)
    (hn : ProfiniteProjective.{w} R N) : ProfiniteProjective.{w} R M := by
  obtain ⟨i, p, hp⟩ := h.retract
  exact hn.retract i p hp

/-- Injectivity passes to any direct factor. -/
theorem IsModuleFactor.injective (h : IsModuleFactor R M N)
    (hn : DiscreteInjective.{w} R N) : DiscreteInjective.{w} R M := by
  obtain ⟨i, p, hp⟩ := h.retract
  exact hn.retract i p hp

variable [CompactSpace R]

/-- Embeddings of injective modules into discrete modules split continuously. -/
theorem DiscreteInjective.exists_retraction [DiscreteTopology N] [IsTopologicalAddGroup N]
    [ContinuousSMul R N] (h : DiscreteInjective.{w} R M)
    (i : M →L[R] N) (hi : Function.Injective i) :
    ∃ p : N →L[R] M, Function.LeftInverse p i := by
  obtain ⟨p, hp⟩ := h.extension i hi (ContinuousLinearMap.id R M)
  exact ⟨p, fun x ↦ DFunLike.congr_fun hp x⟩

/-- An injective discrete module is a factor of every discrete module
containing it. -/
theorem DiscreteInjective.isModuleFactor [DiscreteTopology N] [IsTopologicalAddGroup N]
    [ContinuousSMul R N] [T1Space M] (h : DiscreteInjective.{w} R M)
    (i : M →L[R] N) (hi : Function.Injective i) : IsModuleFactor R M N := by
  obtain ⟨p, hp⟩ := h.exists_retraction i hi
  exact .of_retract i p hp

variable [CompactSpace M] [T2Space M] [IsTopologicalAddGroup M] [TotallyDisconnectedSpace M]
  [ContinuousSMul R M]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- A continuous linear surjection onto a projective profinite module
has a continuous linear section. -/
theorem ProfiniteProjective.exists_section (h : ProfiniteProjective.{w} R M)
    (p : N →L[R] M) (hp : Function.Surjective p) :
    ∃ i : M →L[R] N, Function.RightInverse i p := by
  obtain ⟨i, hi⟩ := h.lifting p hp (ContinuousLinearMap.id R M)
  exact ⟨i, fun x ↦ DFunLike.congr_fun hi x⟩

/-- A projective profinite module is a factor of every profinite module
mapping onto it. -/
theorem ProfiniteProjective.isModuleFactor (h : ProfiniteProjective.{w} R M)
    (p : N →L[R] M) (hp : Function.Surjective p) : IsModuleFactor R M N := by
  obtain ⟨i, hi⟩ := h.exists_section p hp
  exact .of_retract i p hi

end CompletedGroupAlgebra
