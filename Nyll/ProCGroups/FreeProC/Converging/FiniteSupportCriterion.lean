/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FiniteLifting
public import Nyll.ProCGroups.FreeProC.Pointed.OnePoint

/-!
# Testing freeness using finitely supported maps to finite groups
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

/-- A convergent generating family is free if it lifts all finitely
supported generating maps into members of the formation. -/
theorem of_finite_lifts (hC : C.Formation) (hF : HasOpenNormalBasisInClass C F)
    (hc : FamilyConvergesToOneAlongOpenSubgroups ι)
    (hg : TopologicallyGenerates (Set.range ι))
    (hl : ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q],
      C Q → ∀ φ : X → Q, {x | φ x ≠ 1}.Finite → TopologicallyGenerates (Set.range φ) →
        ∃ f : F →ₜ* Q, ∀ x, f (ι x) = φ x) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have : NonarchimedeanGroup F := Duality.nonarchimedean_of_profinite
  let κ := OnePoint.continuousMapMkDiscrete ι 1 hc.to_familyConvergesToOne
  have hb : κ OnePoint.infty = 1 := rfl
  apply (pointed_iff_converging hb).mp
  apply IsEpimorphicallyPointedFreeProCGroupOn.of_finite_lifts hC hF κ.continuous hb
    ((generates_onePoint_iff hb).mpr hg)
  intro Q _ _ _ hQ φ hφ hbase hgen
  rw [OnePoint.continuous_iff_from_discrete, hbase] at hφ
  have hf : {x : X | φ x ≠ 1}.Finite := by
    have ht := FamilyConvergesToOne.to_alongOpenSubgroups hφ
    exact ht ⟨⊥, isOpen_discrete _⟩
  obtain ⟨f, he⟩ := hl Q hQ _ hf ((generates_onePoint_iff hbase).mp hgen)
  exact ⟨f, OnePoint.forall.mpr ⟨by rw [hb, map_one, hbase], he⟩⟩

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
