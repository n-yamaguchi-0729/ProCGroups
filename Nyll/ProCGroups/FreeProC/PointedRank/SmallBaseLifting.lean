/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.BasisWeight
public import Nyll.ProCGroups.FreeProC.PointedRank.Collisions
public import Nyll.ProCGroups.FreeProC.PointedRank.KernelInterpolation
public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteRank

/-!
# Strong lifting for pointed free groups
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open Characterization FiniteGeneration LocalWeight
open scoped Cardinal

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Infinite X]

include hι

/-- Any embedding problem over a smaller base group and with finite
kernel admits a proper solution. -/
theorem hasProperLifts_of_finite_kernel
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B) (hα : Function.Surjective α) (ha : HasOpenNormalBasisInClass C A)
    [Finite α.toMonoidHom.ker] (hw : localWeight B < rho X) : HasProperLifts F α := by
  intro φ hφ
  have hc := φ.continuous.comp hι.continuous_ι
  have hb : (φ ∘ ι) x₀ = 1 := by rw [Function.comp_apply, hι.map_base, map_one]
  have hg := topologicallyGenerates_range_comp_of_surjective φ hφ ι hι.generates_range
  obtain ⟨ξ, hξ, h1, ht, hp⟩ := exists_generating_lift_of_collisions α hα (φ ∘ ι)
    hc hb hg (fun _ hs ↦ exists_collision hc hw hs)
  refine ⟨_, hι.lift_surjective ha ξ hξ h1 ht, hι.hom_ext ?_⟩
  intro x
  change α (hι.lift ha ξ hξ h1 ht (ι x)) = φ (ι x)
  rw [lift_apply]
  exact hp x

/-- Reduction to the finite minimal normal kernels upgrades the small
base lifting property to the full strong lifting property. -/
theorem hasStrongLiftingProperty (hC : C.Formation) :
    HasStrongLiftingProperty F (.proC C) := by
  apply HasStrongLiftingProperty.of_chief (EpimorphismClass.admissible_proC hC)
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb _
  rcases subsingleton_or_nontrivial F with ht | ht
  · rw [localWeight_of_finite (G := F)] at hb
    exact ((one_le_localWeight B).not_gt hb).elim
  rw [hι.localWeight_eq_rho hC] at hb
  have : Finite α.toMonoidHom.ker := he.1.2
  exact hι.hasProperLifts_of_finite_kernel α hα he.1.1.1 hb

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
