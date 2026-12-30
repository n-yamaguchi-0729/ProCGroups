/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.DiscreteLifting
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.TransversalLift
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.Adjunction

/-!
# Lifting a discrete subgroup-module diagram

Coinduction of a discrete surjection is surjective. Lift the
adjoint map in the ambient category and evaluate at the identity
to obtain the required subgroup-linear lifting.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra.SubgroupAction

open GroupAction

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G)

local notation "CGA" => CompletedGroupAlgebraCarrier

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Module (CGA R H) A] [ContinuousSMul (CGA R H) A]

namespace Coinduced

variable {R H A}

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [Module (CGA R H) B] [ContinuousSMul (CGA R H) B] [DiscreteTopology B]

variable {P : Type*} [AddCommGroup P] [TopologicalSpace P]
  [Module (CGA R G) P] [ContinuousSMul (CGA R G) P]

attribute [local instance] restriction continuous_restriction

/-- The adjunction commutes with postcomposition of coefficient morphisms. -/
theorem evaluate_map (p : B →L[CGA R H] A) (F : P →L[CGA R G] Coinduced R H B) :
    evaluate ((map p).comp F) = p.comp (evaluate F) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- A lifting against the coinduced surjection gives a lifting after restriction. -/
theorem lifting_of_coinduced [T2Space G] (hH : IsClosed (H : Set G))
    (h : HasModuleLifting (CGA R G) P (Coinduced R H A) (Coinduced R H B)) :
    HasModuleLifting (CGA R H) P A B := by
  intro p hp f
  obtain ⟨F, hF⟩ := h (map p) (map_surjective hH p hp) (lift f)
  refine ⟨evaluate F, ?_⟩
  rw [← evaluate_map, hF, evaluate_lift]

universe w

/-- Projectivity over the ambient algebra suffices for every discrete
lifting problem over the closed subgroup algebra. -/
theorem discrete_lifting [T2Space G] [CompactSpace R] [T2Space R] [CompactSpace P]
    (hH : IsClosed (H : Set G)) (hP : ProfiniteProjective.{w} (CGA R G) P) :
    HasModuleLifting (CGA R H) P A B := by
  let : CompactSpace (CGA R G) := completedGroupAlgebra_compactSpace G R
  exact lifting_of_coinduced hH hP.discrete_lifting

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
