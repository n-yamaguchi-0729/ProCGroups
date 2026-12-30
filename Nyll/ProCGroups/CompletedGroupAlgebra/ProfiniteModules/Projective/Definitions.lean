/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.Definitions

/-!
# Projective profinite modules and injective discrete modules

The lifting and extension properties are stated with continuous linear maps.
The ambient universe of the test diagrams is a separate parameter. Finite
diagrams will suffice by Ribes–Zalesskii, Lemmas 5.4.1 and 5.4.3.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w

/-- The extension property for one pair of modules. -/
def HasModuleExtension (R Q A B : Type*) [Ring R] [AddCommGroup Q] [AddCommGroup A]
    [AddCommGroup B] [Module R Q] [Module R A] [Module R B] [TopologicalSpace Q]
    [TopologicalSpace A] [TopologicalSpace B] : Prop :=
  ∀ (i : A →L[R] B), Function.Injective i →
    ∀ f : A →L[R] Q, ∃ g : B →L[R] Q, g.comp i = f

/-- The lifting property for one pair of modules, with a surjection from
`B` to `A`. -/
def HasModuleLifting (R P A B : Type*) [Ring R] [AddCommGroup P] [AddCommGroup A]
    [AddCommGroup B] [Module R P] [Module R A] [Module R B] [TopologicalSpace P]
    [TopologicalSpace A] [TopologicalSpace B] : Prop :=
  ∀ (p : B →L[R] A), Function.Surjective p →
    ∀ f : P →L[R] A, ∃ g : P →L[R] B, p.comp g = f

/-- Injectivity in the category of discrete topological modules. -/
def DiscreteInjective (R Q : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup Q]
    [Module R Q] [TopologicalSpace Q] : Prop :=
  ∀ (A B : Type w) [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    [ContinuousSMul R A] [ContinuousSMul R B] [DiscreteTopology A] [DiscreteTopology B],
    HasModuleExtension R Q A B

/-- Injectivity tested on finite discrete modules. -/
def FiniteExtension (R Q : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup Q]
    [Module R Q] [TopologicalSpace Q] : Prop :=
  ∀ (A B : Type w) [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    [ContinuousSMul R A] [ContinuousSMul R B] [DiscreteTopology A] [DiscreteTopology B]
    [Finite A] [Finite B], HasModuleExtension R Q A B

/-- Projectivity in the category of profinite topological modules. -/
def ProfiniteProjective (R P : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup P]
    [Module R P] [TopologicalSpace P] : Prop :=
  ∀ (A B : Type w) [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    [ContinuousSMul R A] [ContinuousSMul R B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B],
    HasModuleLifting R P A B

/-- Projectivity tested on finite discrete modules. -/
def FiniteLifting (R P : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup P]
    [Module R P] [TopologicalSpace P] : Prop :=
  ∀ (A B : Type w) [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    [ContinuousSMul R A] [ContinuousSMul R B] [DiscreteTopology A] [DiscreteTopology B]
    [Finite A] [Finite B], HasModuleLifting R P A B

variable {R M : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M]

/-- Injectivity implies the finite extension test. -/
theorem DiscreteInjective.finite (h : DiscreteInjective.{w} R M) : FiniteExtension.{w} R M := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h A B

/-- Projectivity implies the finite lifting test. -/
theorem ProfiniteProjective.finite (h : ProfiniteProjective.{w} R M) : FiniteLifting.{w} R M := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h A B

end CompletedGroupAlgebra
