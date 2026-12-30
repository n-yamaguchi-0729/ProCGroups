/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CoordinateDensity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.FiniteTargets

/-!
# A free module from any finite presentation

For a finite discrete target the generator function factors through one
finite stage. Linear extension there gives the required map. Passing to
finite quotients gives the full result for profinite targets, including
the pointed case of Ribes–Zalesskii, Proposition 5.2.2.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {I : Type*} [Preorder I] (S : InverseSystem (I := I)) [∀ i, Finite (S.X i)]
  (Z : Set S.inverseLimit)

variable [IsDirectedOrder I] [∀ i, DiscreteTopology (S.X i)]

variable [Nonempty I]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N]

/-- Any map from the limit into a finite discrete module that vanishes on
the prescribed subset extends uniquely and continuously. -/
theorem hasLiftTo_limitBasis_finite [Finite N] [DiscreteTopology N] :
    HasLiftTo R Z (limitBasis R S Z) N := by
  intro f hf hz
  obtain ⟨i, u, _, hu⟩ := S.factors_through_projection_finite
    (fun i j ↦ exists_ge_ge i j) f hf
  have hzero : ∀ y ∈ S.projection i '' Z, u y = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (congrFun hu x).symm.trans (hz x hx)
  let F := (finiteLift R (S.projection i '' Z) u).comp
    (CompactOpenHom.projectionLinear R (coordinateSystem R S Z) i)
  have he (x : S.inverseLimit) : F (limitBasis R S Z x) = f x :=
    (finiteLift_basis R _ u hzero (S.projection i x)).trans (congrFun hu x).symm
  exact ⟨F, he, fun G hG ↦ limitModule_ext R S Z fun x ↦ (hG x).trans (he x).symm⟩

variable [CompactSpace R] [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]

/-- The coordinate limit has the universal property of a free profinite module
with prescribed vanishing set. This holds for every finite discrete presentation. -/
theorem hasLiftTo_limitBasis : HasLiftTo R Z (limitBasis R S Z) N := by
  apply hasLiftTo_of_finite
  intro D _ _ _ _ _ _ _
  exact hasLiftTo_limitBasis_finite R S Z

/-- Specializing the finite-stage construction to the empty vanishing set
gives ordinary free profinite modules. -/
theorem limitBasis_unpointed (f : S.inverseLimit → N) (hf : Continuous f) :
    ∃! F : LimitModule R S ∅ →L[R] N, ∀ x, F (limitBasis R S ∅ x) = f x :=
  hasLiftTo_empty_iff.mp (hasLiftTo_limitBasis R S ∅) f hf

/-- The pointed free profinite module is obtained by omitting the coordinate
of the distinguished point at every stage. -/
theorem limitBasis_pointed (p : S.inverseLimit) (f : S.inverseLimit → N) (hf : Continuous f)
    (hp : f p = 0) :
    ∃! F : LimitModule R S {p} →L[R] N, ∀ x, F (limitBasis R S {p} x) = f x :=
  (hasLiftTo_singleton_iff p).mp (hasLiftTo_limitBasis R S {p}) f hf hp

end FreeModule

end CompletedGroupAlgebra
