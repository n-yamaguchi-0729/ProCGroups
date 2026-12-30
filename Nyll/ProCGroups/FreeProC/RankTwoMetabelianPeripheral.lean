/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankTwoMetabelianDerivedBasis
public import Nyll.ProCGroups.FreeProC.DerivedCyclicCoordinates
public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedCoefficientAugmentation

/-! # Peripheral IA rigidity of the rank-two free profinite metabelian group -/

@[expose] public section

noncomputable section

open FoxDifferential CrowellExactSequence
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian ProCGroups.Completion
open scoped commutatorElement

namespace ProCGroups.FreeProC

universe u

local notation "C" => FiniteGroupClass.allFinite
local notation "i₀" => (ULift.up (0 : Fin 2))
local notation "i₁" => (ULift.up (1 : Fin 2))

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
variable (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "H" => TopologicalAbelianization F
local notation "M" => FullMetabelianQuotient F
local notation "p" => fullMetabelianAbelianProjection F
local notation "q" => fullMetabelianMk F
local notation "μ" => freeProCChosenULiftFamilyOfBasisCard D hr
local notation "x" => q (μ i₀)
local notation "y" => q (μ i₁)

/-- The two chosen generators still topologically generate the full metabelian quotient. -/
theorem topologicallyGenerates_rankTwoMetabelian :
    Generation.TopologicallyGenerates ({x, y} : Set M) := by
  let hμ := isFreeProfiniteChosenFamilyOfBasisCard D hr
  have hg := Generation.topologicallyGenerates_image_of_continuousMonoidHom_surjective q
    (QuotientGroup.mk'_surjective _) hμ.generates_range
  have hImage : q '' Set.range μ = ({x, y} : Set M) := by
    rw [← Set.range_comp]
    ext g
    constructor
    · rintro ⟨⟨i⟩, rfl⟩
      have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
      rcases hi i with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact ⟨i₀, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hg
        exact ⟨i₁, rfl⟩
  rwa [hImage] at hg

/-- An IA endomorphism preserving the closed cyclic subgroup of the chosen commutator is inner
on the actual rank-two free profinite metabelian quotient. -/
theorem exists_conjugation_of_rankTwoMetabelianPeripheralIA
    (f : M →ₜ* M) (hf : ∀ g, p (f g) = p g)
    (hperiph : f ⁅x, y⁆ ∈ (Subgroup.zpowers ⁅x, y⁆).topologicalClosure) :
    ∃ k : (p).toMonoidHom.ker, ∀ g, f g = (k : M) * g * (k : M)⁻¹ := by
  obtain ⟨E, _, hE, hγ, hAct⟩ := exists_rankTwoMetabelianDerivedBasis D hr
  let hμ := isFreeProfiniteChosenFamilyOfBasisCard D hr
  obtain ⟨e, he⟩ := exists_freeProfiniteAbelianizationCoordinates hμ
  have hne : (i₀ : ULift.{u} (Fin 2)) ≠ i₁ := by decide
  have hall (i : ULift.{u} (Fin 2)) : i = i₀ ∨ i = i₁ := by
    obtain ⟨i⟩ := i
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
    rcases hi i with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply exists_conjugation_of_peripheralIA_of_derivedCoordinates (p).toMonoidHom
    (zcGroupLike C H) E hE hAct (zcCompletedGroupAlgebraCoeffMap C H)
    (continuous_zcCompletedGroupAlgebraCoeffMap C H) (zcCompletedGroupAlgebraAugmentation C H)
    (zcCompletedGroupAlgebraAugmentation_coeffMap C H)
    (zcCompletedGroupAlgebraAugmentation_groupLike C H) x y
    (topologicallyGenerates_rankTwoMetabelian D hr)
    (hγ _ rfl) ?_ f hf hperiph
  intro r s h
  obtain ⟨t, hs, hr⟩ := exists_zcGroupLike_profiniteIntegerCoordinates_syzygy e hne hall
    (he i₀) (he i₁) s r h
  exact ⟨t, hr, hs⟩

end ProCGroups.FreeProC
