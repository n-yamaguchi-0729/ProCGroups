/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ChangeOfDiagram
public import Mathlib.Topology.Algebra.Module.TransferInstance
public import Mathlib.Logic.Small.Basic

/-!
# Universe independence of finite tests

Each finite module can be transported to the chosen universe of test
diagrams. Therefore lifting and extension on finite modules can be used
for finite objects in arbitrary universes.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe w v

section Shrink

variable {X : Type*} [Small.{w} X]

local instance [Finite X] : Finite (Shrink.{w} X) :=
  Finite.of_injective (equivShrink X).symm (equivShrink X).symm.injective

local instance [TopologicalSpace X] [DiscreteTopology X] : DiscreteTopology (Shrink.{w} X) :=
  (Shrink.homeomorph X).discreteTopology

local instance [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] :
    IsTopologicalAddGroup (Shrink.{w} X) :=
  (Shrink.continuousLinearEquiv ℤ X).toContinuousAddEquiv.isTopologicalAddGroup

local instance {R : Type*} [Ring R] [TopologicalSpace R] [TopologicalSpace X] [AddCommGroup X]
    [Module R X] [ContinuousSMul R X] : ContinuousSMul R (Shrink.{w} X) :=
  (Shrink.continuousLinearEquiv R X).continuousSMul

variable {R M A B : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [AddCommGroup B] [Module R B]
  [TopologicalSpace B]
variable [TopologicalSpace R] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
  [ContinuousSMul R A] [ContinuousSMul R B] [DiscreteTopology A] [DiscreteTopology B]
  [Finite A] [Finite B]

/-- Extension on finite diagrams works in any pair of universes. -/
theorem FiniteExtension.extension (h : FiniteExtension.{w} R M) :
    HasModuleExtension R M A B := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨_, ⟨d⟩⟩ := Finite.exists_equiv_fin B
  have : Small.{w} A := small_of_injective e.injective
  have : Small.{w} B := small_of_injective d.injective
  exact (h (Shrink.{w} A) (Shrink.{w} B)).congr
    (Shrink.continuousLinearEquiv R A) (Shrink.continuousLinearEquiv R B)

/-- Lifting on finite diagrams works in any pair of universes. -/
theorem FiniteLifting.lifting (h : FiniteLifting.{w} R M) :
    HasModuleLifting R M A B := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨_, ⟨d⟩⟩ := Finite.exists_equiv_fin B
  have : Small.{w} A := small_of_injective e.injective
  have : Small.{w} B := small_of_injective d.injective
  exact (h (Shrink.{w} A) (Shrink.{w} B)).congr
    (Shrink.continuousLinearEquiv R A) (Shrink.continuousLinearEquiv R B)

/-- The choice of universe for the finite extension test is immaterial. -/
theorem FiniteExtension.changeUniverse (h : FiniteExtension.{w} R M) :
    FiniteExtension.{v} R M := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h.extension

/-- The choice of universe for the finite lifting test is immaterial. -/
theorem FiniteLifting.changeUniverse (h : FiniteLifting.{w} R M) :
    FiniteLifting.{v} R M := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h.lifting

end Shrink

end CompletedGroupAlgebra
