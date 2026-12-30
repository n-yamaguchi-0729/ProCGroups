/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.HomExactness

/-!
# Characterizing discrete injectives by exactness

Either of the two categories suffices for testing exactness of Hom into
a discrete module. For the converse it suffices to take a short exact
sequence of finite modules formed with a cokernel.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open CompactOpenHom

universe v w

variable {R M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [CompactSpace R] [DiscreteTopology M] [ContinuousSMul R M]

/-- Injectivity is equivalent to exactness of Hom into the module on
short exact sequences of profinite modules. -/
theorem discreteInjective_iff_hom_profinite_exact :
    DiscreteInjective.{v} R M ↔
    ∀ (A B C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
      [IsTopologicalAddGroup C] [ContinuousSMul R A] [ContinuousSMul R B] [ContinuousSMul R C]
      [CompactSpace A] [CompactSpace B] [CompactSpace C] [T2Space A] [T2Space B] [T2Space C]
      [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace C]
      (i : C →L[R] B) (p : B →L[R] A), Function.Injective i → Function.Exact i p →
        Function.Surjective p → PreExact M i p := by
  constructor
  · intro h A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i p hi he hp
    exact h.hom_profinite_exact hi he hp
  · intro h
    apply (discreteInjective_iff_finiteExtension.{w, v}).mpr
    intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    apply extension_of_preExact
    intro i hi
    let D := LinearMap.range i.toLinearMap
    have : DiscreteTopology (B ⧸ D) :=
      QuotientAddGroup.discreteTopology (N := D.toAddSubgroup) (isOpen_discrete _)
    have : Finite (B ⧸ D) := Finite.of_surjective _ D.mkQ_surjective
    exact h (B ⧸ D) B A i D.mkQL hi (LinearMap.exact_map_mkQ_range i.toLinearMap)
      D.mkQ_surjective

omit [ContinuousSMul R M] in
/-- Injectivity is equivalent to exactness of Hom into the module on
short exact sequences of discrete modules. -/
theorem discreteInjective_iff_hom_discrete_exact :
    DiscreteInjective.{v} R M ↔
    ∀ (A B C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
      [IsTopologicalAddGroup C] [ContinuousSMul R A] [ContinuousSMul R B] [ContinuousSMul R C]
      [DiscreteTopology A] [DiscreteTopology B] [DiscreteTopology C]
      (i : C →L[R] B) (p : B →L[R] A), Function.Injective i → Function.Exact i p →
        Function.Surjective p → PreExact M i p := by
  constructor
  · intro h A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i p hi he hp
    exact h.hom_discrete_exact hi he hp
  · intro h
    apply (discreteInjective_iff_finiteExtension.{w, v}).mpr
    intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    apply extension_of_preExact
    intro i hi
    let D := LinearMap.range i.toLinearMap
    have : DiscreteTopology (B ⧸ D) :=
      QuotientAddGroup.discreteTopology (N := D.toAddSubgroup) (isOpen_discrete _)
    have : Finite (B ⧸ D) := Finite.of_surjective _ D.mkQ_surjective
    exact h (B ⧸ D) B A i D.mkQL hi (LinearMap.exact_map_mkQ_range i.toLinearMap)
      D.mkQ_surjective

end CompletedGroupAlgebra
