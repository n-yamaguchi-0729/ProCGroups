/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Properties
public import Nyll.ProCGroups.FreeProC.Pointed.Lifting
public import Nyll.ProCGroups.ProC.Quotients.EpimorphismSections

/-!
# Weak solutions from pointed free pro-class groups
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open Characterization

include hι

/-- A pointed free group for a variety lifts arbitrary maps along
pro-`C` epimorphisms. The prescribed map need not be surjective. -/
theorem exists_lift_along_epimorphism (hC : C.Variety)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [T2Space B]
    (ha : HasOpenNormalBasisInClass C A) (α : A →ₜ* B) (hα : Function.Surjective α)
    (φ : F →ₜ* B) : ∃ ψ : F →ₜ* A, α.comp ψ = φ := by
  obtain ⟨s, hs, hr, hb⟩ := exists_continuousSection_of_surjective α hα
  let f := s ∘ φ ∘ ι
  have hc : Continuous f := hs.comp (φ.continuous.comp hι.continuous_ι)
  have he : f x₀ = 1 := by
    change s (φ (ι x₀)) = 1
    rw [hι.map_base, map_one, hb]
  obtain ⟨ψ, hp, _⟩ := hι.existsUnique_lift_of_variety ha f hc he hC
  refine ⟨ψ, hι.hom_ext fun x ↦ ?_⟩
  exact (congrArg α (hp x)).trans (hr (φ (ι x)))

/-- Every pro-`C` embedding problem for a pointed free group for
a variety has a weak solution. -/
theorem hasWeakLiftingProperty (hC : C.Variety) :
    HasWeakLiftingProperty F (.proC C) := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he φ _
  exact hι.exists_lift_along_epimorphism hC he.1 α hα φ

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
