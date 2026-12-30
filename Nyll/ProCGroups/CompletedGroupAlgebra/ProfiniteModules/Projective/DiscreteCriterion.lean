/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.FiniteSubmoduleExtension

/-!
# The finite criterion for injective discrete modules

Maximal extensions are total since a discrete module over a compact ring
is the union of its finite submodules. This proves Ribes–Zalesskii, Lemma
5.4.3 directly, without assuming any dual projectivity criterion.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w v

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]

variable [TopologicalSpace R]

/-- A retract of an injective discrete module is injective. -/
theorem DiscreteInjective.retract (h : DiscreteInjective.{w} R M)
    (e : A →L[R] M) (r : M →L[R] A) (hr : Function.LeftInverse r e) :
    DiscreteInjective.{w} R A := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _
  exact (h X Y).retract e r hr

variable [CompactSpace R]

/-- The finite extension test solves extension problems into arbitrary
discrete ambient modules, in any universe. -/
theorem FiniteExtension.extend [IsTopologicalAddGroup B] [DiscreteTopology B]
    [ContinuousSMul R B] (h : FiniteExtension.{w} R M) : HasModuleExtension R M A B := by
  intro i hi f
  have : Fact (Function.Injective i.toLinearMap) := ⟨hi⟩
  obtain ⟨g, hg⟩ := FiniteExtension.exists_extension_of_domain_eq_top i.toLinearMap f.toLinearMap
    (h.domain_eq_top i.toLinearMap f.toLinearMap)
  exact ⟨⟨g, continuous_of_discreteTopology⟩,
    ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hg x⟩

/-- The finite extension test implies discrete injectivity. -/
theorem FiniteExtension.injective (h : FiniteExtension.{w} R M) : DiscreteInjective.{v} R M := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _
  exact h.extend

/-- Injectivity of a discrete module is equivalent to the finite extension
property (Ribes–Zalesskii, Lemma 5.4.3). -/
theorem discreteInjective_iff_finiteExtension :
    DiscreteInjective.{v} R M ↔ FiniteExtension.{w} R M :=
  ⟨fun h ↦ h.finite.changeUniverse, fun h ↦ h.injective⟩

/-- Injectivity extends across choices of the universe of test diagrams. -/
theorem DiscreteInjective.changeUniverse (h : DiscreteInjective.{w} R M) :
    DiscreteInjective.{v} R M :=
  h.finite.injective

/-- An injective discrete module solves extension problems with test objects
in possibly different universes. -/
theorem DiscreteInjective.extension [IsTopologicalAddGroup B] [DiscreteTopology B]
    [ContinuousSMul R B] (h : DiscreteInjective.{w} R M) : HasModuleExtension R M A B :=
  h.finite.extend

end CompletedGroupAlgebra
