/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.GeneratorBounds
public import Nyll.ProCGroups.FreeProC.Lifting.Properties
public import Nyll.ProCGroups.FiniteGeneration.GeneratingLifts

/-!
# Proper solutions from lifts of convergent generators
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open Characterization FiniteGeneration
open scoped Cardinal

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]

include hι

/-- A convergent generating lift of the images of the free letters
gives a proper solution with exactly the specified letter values. -/
theorem exists_proper_lift_of_generators (ha : HasOpenNormalBasisInClass C A)
    (α : A →ₜ* B) (φ : F →ₜ* B) (ξ : X → A)
    (hc : FamilyConvergesToOneAlongOpenSubgroups ξ) (hg : TopologicallyGenerates (Set.range ξ))
    (he : ∀ x, α (ξ x) = φ (ι x)) :
    ∃ ψ : F →ₜ* A, Function.Surjective ψ ∧ α.comp ψ = φ ∧ ∀ x, ψ (ι x) = ξ x := by
  let ψ := hι.liftHom ha ξ hc hg
  have hp (x) : ψ (ι x) = ξ x := hι.liftHom_apply ha ξ hc hg x
  refine ⟨ψ, ?_, hι.hom_ext fun x ↦ (congrArg α (hp x)).trans (he x), hp⟩
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range ψ hg
  rintro _ ⟨x, rfl⟩
  exact ⟨ι x, hp x⟩

/-- For a finite free basis, Gaschütz lifting gives a proper solution
as soon as the covering group has the stated rank bound. -/
theorem hasProperLifts_of_finite_basis [Finite X] [IsTopologicalGroup B]
    (ha : HasOpenNormalBasisInClass C A) (α : A →ₜ* B) (hα : Function.Surjective α)
    (hr : convergentGeneratorRank A ≤ some (#X)) : HasProperLifts F α := by
  intro φ hφ
  obtain ⟨a⟩ := (convergentGeneratorRank_le_iff_family X).mp hr
  have hg := topologicallyGenerates_range_comp_of_surjective φ hφ ι hι.generates_range
  obtain ⟨ξ, he, ht⟩ := exists_generating_lift α hα ⟨a, a.generates⟩ (φ ∘ ι) hg
  obtain ⟨ψ, hs, hp, _⟩ := hι.exists_proper_lift_of_generators ha α φ ξ
    (.of_finite_domain ξ) ht (congrFun he)
  exact ⟨ψ, hs, hp⟩

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
