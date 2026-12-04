/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxReduction
public import Mathlib.Data.Fintype.BigOperators

/-!
# Vanishing of the actual reduced Fox tail

The original conjugacy and tame powering hypotheses supply every premise of the nonlinear
lowest-degree argument. The distinguished generator row is removed using its proved reduced
p-adic power formula. No scalar Jacobian, exact chain rule, or reduced eigenrelation is
assumed separately.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- Erasing a variable leaves the constant coefficient unchanged. -/
theorem constantCoeff_eraseVariable (i : σ) (f : MvPowerSeries σ R) :
    constantCoeff (eraseVariable i f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eraseVariable,
    Finsupp.zero_apply, ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply]

end MvPowerSeries

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open MvPowerSeries.WithPiTopology

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- Every actual reduced group scalar has constant coefficient one. -/
theorem constantCoeff_freeProPMetabelianReducedScalar
    (i₀ : ULift.{u} (Fin r)) (g : 𝓜) :
    MvPowerSeries.constantCoeff (freeProPMetabelianReducedScalar p sourceData hbasis i₀ g) = 1 := by
  rw [freeProPMetabelianReducedScalar_apply, MvPowerSeries.constantCoeff_eraseVariable,
    constantCoeff_chosenPowerSeriesInverse, proPCompletedAugmentation_metabelianScalar]

/-- The reduced vector retains exactly the actual abelian constant coordinates. -/
theorem constantCoeff_freeProPMetabelianReducedFoxVector
    (i₀ : ULift.{u} (Fin r)) (g : 𝓜) (j : ULift.{u} (Fin r)) :
    MvPowerSeries.constantCoeff
      (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ g j) =
      (freeProPChosenAbelianCoordinates p sourceData hbasis
        (freeProPMetabelianAbelianProjection p sourceData hbasis g) j).toAdd := by
  rw [freeProPMetabelianReducedFoxVector_apply, MvPowerSeries.constantCoeff_eraseVariable,
    freeProPMetabelianPowerSeriesVector, constantCoeff_chosenPowerSeriesInverse,
    proPCompletedAugmentation_FoxVector]

/-- Reduction preserves the standard actual Fox vectors of the chosen generators. -/
theorem freeProPMetabelianReducedFoxVector_generator
    (i₀ i : ULift.{u} (Fin r)) :
    freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) =
      Pi.single i (1 : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) := by
  funext j
  rw [freeProPMetabelianReducedFoxVector_apply, freeProPMetabelianPowerSeriesVector,
    freeProPMetabelianFoxVector_generator]
  by_cases hji : j = i
  · subst j
    simp only [Pi.single_eq_same, map_one]
  · simp only [Pi.single_eq_of_ne hji, map_zero]

/-- The actual reduced Jacobian has the same scalar constant matrix as the original Jacobian. -/
theorem constantCoeff_freeProPMetabelianReducedFoxJacobian
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (i j : ULift.{u} (Fin r)) :
    MvPowerSeries.constantCoeff
      (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
        (η (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j) =
      if i = j then q else 0 := by
  rw [freeProPMetabelianReducedFoxVector_apply, MvPowerSeries.constantCoeff_eraseVariable,
    freeProPMetabelianPowerSeriesVector]
  exact constantCoeff_freeProPMetabelianFoxJacobian p sourceData hbasis η q hη i j

/-- The original tame conjugacy hypotheses force every reduced Fox coordinate away
from the distinguished generator to vanish. -/
theorem freeProPMetabelianReducedFoxVector_tail_eq_zero
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜)
    (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hx : η (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (z h : 𝓜)
    (hab : freeProPMetabelianAbelianProjection p sourceData hbasis z =
      freeProPMetabelianAbelianProjection p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)))
    (heigen : h * η z * h⁻¹ =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) z
        (Multiplicative.ofAdd (q : ℤ_[p]))) :
    ∀ j : ULift.{u} (Fin r), j ≠ i₀ →
      freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z j = 0 := by
  classical
  let x : ULift.{u} (Fin r) → 𝓜 := fun i => toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)
  let d := freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
  let ρ := freeProPMetabelianReducedScalar p sourceData hbasis i₀
  let a := padicVariableSubstitution (I := ULift.{u} (Fin r)) p (q : ℤ_[p])
  let v : {j : ULift.{u} (Fin r) // j ≠ i₀} →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun j => d z j.val
  let m : {j : ULift.{u} (Fin r) // j ≠ i₀} →
      {j : ULift.{u} (Fin r) // j ≠ i₀} →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun i j => ρ h * d (η (x i.val)) j.val
  have hz : ρ z = 1 := by
    apply freeProPMetabelianReducedScalar_eq_one_of_scalar_eq_generator
    exact congrArg (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐) hab
  have hrow (j : {j : ULift.{u} (Fin r) // j ≠ i₀}) : d (η (x i₀)) j.val = 0 := by
    change freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ (η (x i₀)) j.val = 0
    rw [hx, freeProPMetabelianReducedFoxVector_padicPower p sourceData hbasis i₀ (x i₀)
      (freeProPMetabelianReducedScalar_generator p sourceData hbasis i₀)]
    change (q : ℤ_[p]) • (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) j.val) = 0
    rw [freeProPMetabelianReducedFoxVector_generator, Pi.single_eq_of_ne j.property, smul_zero]
  have hm (i j : {j : ULift.{u} (Fin r) // j ≠ i₀}) :
      MvPowerSeries.constantCoeff (m i j) = if i = j then (q : ℤ_[p]) else 0 := by
    change MvPowerSeries.constantCoeff (ρ h * d (η (x i.val)) j.val) = _
    rw [map_mul, constantCoeff_freeProPMetabelianReducedScalar, one_mul,
      constantCoeff_freeProPMetabelianReducedFoxJacobian p sourceData hbasis i₀ η
        (q : ℤ_[p]) hη]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hij (Subtype.ext h)), ite_eq_right hij]
  have hv₀ (j : {j : ULift.{u} (Fin r) // j ≠ i₀}) :
      MvPowerSeries.constantCoeff (v j) = 0 := by
    change MvPowerSeries.constantCoeff
      (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z j.val) = 0
    rw [constantCoeff_freeProPMetabelianReducedFoxVector, hab]
    have hc := congrArg
      (fun b : ULift.{u} (Fin r) → Multiplicative ℤ_[p] => (b j.val).toAdd)
      (freeProPChosenAbelianCoordinates_projection_generator p sourceData hbasis i₀)
    rw [Pi.mulSingle_eq_of_ne j.property, toAdd_one] at hc
    exact hc
  have hv (j : {j : ULift.{u} (Fin r) // j ≠ i₀}) :
      (∑ i, MvPowerSeries.subst a (v i) * m i j) = (q : ℤ_[p]) • v j := by
    have he := congrFun
      (freeProPMetabelianReducedFoxVector_conjugacy_eigenrelation p sourceData hbasis i₀
        η (q : ℤ_[p]) hη z h hz heigen) j.val
    change ρ h * d (η z) j.val = (q : ℤ_[p]) • d z j.val at he
    have hc := freeProPMetabelianReducedFoxVector_chainRule p sourceData hbasis i₀
      η (q : ℤ_[p]) hη z j.val
    change (∑ i : ULift.{u} (Fin r),
      MvPowerSeries.subst a (d z i) * d (η (x i)) j.val) = d (η z) j.val at hc
    rw [← hc, Finset.mul_sum] at he
    have hterm (i : ULift.{u} (Fin r)) :
        ρ h * (MvPowerSeries.subst a (d z i) * d (η (x i)) j.val) =
          MvPowerSeries.subst a (d z i) * (ρ h * d (η (x i)) j.val) := by ring
    simp only [hterm] at he
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, hrow j, mul_zero, mul_zero, zero_add] at he
    exact he
  have hzero : v = 0 := MvPowerSeries.vector_eq_zero_of_semilinear_eigen_eq a
    (padicVariableSubstitution_hasSubst p (q : ℤ_[p]))
    (padicVariableSubstitution_constantCoeff p (q : ℤ_[p])) q hq
    (padicVariableSubstitution_linearPart p (q : ℤ_[p])) m hm v hv₀ hv
  intro j hj
  exact congrFun hzero ⟨j, hj⟩

end CrowellExactSequence
