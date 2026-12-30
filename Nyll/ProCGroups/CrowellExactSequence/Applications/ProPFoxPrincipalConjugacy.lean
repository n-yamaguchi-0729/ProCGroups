/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxConjugacyTail
public import Nyll.ProCGroups.CrowellExactSequence.Applications.MetabelianCenter

/-!
# Conjugation from equality of actual reduced Fox vectors

The existing principal-difference conjugator criterion is applied to the actual
differential. Its exactness input is the already proved actual zero-boundary realization
theorem. No new exactness theorem is assumed.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis
local notation "s" => freeProPMetabelianFoxScalar p sourceData hbasis

/-- Equality with the distinguished reduced vector gives an actual conjugator. -/
theorem exists_freeProPMetabelian_conjugator_of_reduced_vector_eq
    (i₀ : ULift.{u} (Fin r)) (z : 𝓜)
    (hab : s z = s (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)))
    (hred : freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z =
      Pi.single i₀ (1 : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p])) :
    ∃ c : 𝓜, s c = 1 ∧ c * z * c⁻¹ =
      toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀) := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  let : IsDomain Λ := isDomain_freeProPCompletedGroupAlgebra p sourceData
  let x := toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)
  let boundary := freeProPMetabelianFoxBoundary p sourceData hbasis
  have hequal (j : ULift.{u} (Fin r)) :
      MvPowerSeries.eraseVariable i₀ (freeProPMetabelianPowerSeriesVector p sourceData hbasis z j) =
        MvPowerSeries.eraseVariable i₀
          (freeProPMetabelianPowerSeriesVector p sourceData hbasis x j) := by
    change freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z j =
      freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ x j
    rw [hred]
    exact (congrFun (freeProPMetabelianReducedFoxVector_generator p sourceData hbasis i₀ i₀) j).symm
  obtain ⟨a, ha⟩ := MvPowerSeries.exists_vector_difference_of_eraseVariable_eq i₀
    (freeProPMetabelianPowerSeriesVector p sourceData hbasis z)
    (freeProPMetabelianPowerSeriesVector p sourceData hbasis x) hequal
  let v : ULift.{u} (Fin r) → Λ :=
    fun j => freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis (a j)
  have hdiff : D z - D x = (s x - 1) • v := by
    funext j
    have hj := congrArg (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis) (ha j)
    rw [map_sub, freeProPMetabelianPowerSeriesVector, freeProPMetabelianPowerSeriesVector,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_mul,
      freeProPChosenCompletedPowerSeriesEquiv_X] at hj
    exact hj
  have hexact : Function.Exact
      ((freeProPMetabelianFoxVector p sourceData hbasis).restrictTrivialSubgroupAddMonoidHom
        (freeProPMetabelianFoxScalar p sourceData hbasis).ker (fun c => c.property)) boundary := by
    intro w
    constructor
    · intro hw
      obtain ⟨g, hg, hd⟩ := freeProPMetabelianFoxVector_exists_of_boundary_eq_zero
        p sourceData hbasis w hw
      exact ⟨Additive.ofMul ⟨g, hg⟩, hd⟩
    · rintro ⟨g, rfl⟩
      change boundary (D ((Additive.toMul g :
        (freeProPMetabelianFoxScalar p sourceData hbasis).ker) : 𝓜)) = 0
      rw [freeProPMetabelianFoxBoundary_vector, (Additive.toMul g).property, sub_self]
  exact exists_kernel_conjugator_of_scalarCrossedHom_difference
    (freeProPMetabelianFoxScalar p sourceData hbasis)
    (freeProPMetabelianFoxVector p sourceData hbasis) boundary
    (freeProPMetabelianFoxVector_faithful p sourceData hbasis)
    (freeProPMetabelianFoxBoundary_vector p sourceData hbasis) hexact x z
    (freeProPMetabelianFoxScalar_generator_ne_one p sourceData hbasis i₀) hab v hdiff

end CrowellExactSequence
