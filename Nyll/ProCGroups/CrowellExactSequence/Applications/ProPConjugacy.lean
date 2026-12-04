/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPFoxPrincipalConjugacy
public import Nyll.ProCGroups.Generation.ProPFoxScalarMonomial
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicMonomialClassification

/-!
# The actual tame conjugacy criterion

Every Fox action, scalar, power-series coordinate and p-adic power is the previously
constructed object for the original free pro-p metabelian quotient. Normalization of the
remaining series is performed algebraically before choosing the actual group conjugator.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

/-- Repeating the same variable erasure has no further effect. -/
theorem eraseVariable_idempotent {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) (f : MvPowerSeries σ R) : eraseVariable i (eraseVariable i f) = eraseVariable i f := by
  ext d
  simp only [coeff_eraseVariable]
  by_cases hd : d i = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]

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

/-- Once the actual tail vanishes, the remaining coordinate satisfies the original twisted
binomial fixed-series equation. -/
theorem freeProPMetabelianReducedFoxVector_first_eigenrelation
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ)
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hx : η (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (z h : 𝓜) (hz : freeProPMetabelianReducedScalar p sourceData hbasis i₀ z = 1)
    (htail : ∀ j : ULift.{u} (Fin r), j ≠ i₀ →
      freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z j = 0)
    (heigen : h * η z * h⁻¹ =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) z
        (Multiplicative.ofAdd (q : ℤ_[p]))) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ h *
      MvPowerSeries.subst (padicVariableSubstitution p (q : ℤ_[p]))
        (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z i₀) =
      freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z i₀ := by
  let : IsDomain (MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) := NoZeroDivisors.to_isDomain _
  let x := toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)
  let d := freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
  let ρ := freeProPMetabelianReducedScalar p sourceData hbasis i₀
  let B := d z i₀
  let a := padicVariableSubstitution (I := ULift.{u} (Fin r)) p (q : ℤ_[p])
  have hxvec : d x i₀ = 1 := by
    have hxv := congrFun
      (freeProPMetabelianReducedFoxVector_generator p sourceData hbasis i₀ i₀) i₀
    rw [Pi.single_eq_same] at hxv
    exact hxv
  have hrow : d (η x) i₀ = (q : ℤ_[p]) • (1 : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) := by
    change freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ (η x) i₀ = _
    rw [hx, freeProPMetabelianReducedFoxVector_padicPower p sourceData hbasis i₀ x
      (freeProPMetabelianReducedScalar_generator p sourceData hbasis i₀)]
    change (q : ℤ_[p]) • (d x i₀) = _
    rw [hxvec]
  have hfirst : d (η z) i₀ = MvPowerSeries.subst a B * MvPowerSeries.C (q : ℤ_[p]) := by
    have hc := freeProPMetabelianReducedFoxVector_chainRule p sourceData hbasis i₀
      η (q : ℤ_[p]) hη z i₀
    have hsum : (∑ i : ULift.{u} (Fin r),
        MvPowerSeries.subst a (d z i) * d (η (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) i₀) =
        MvPowerSeries.subst a B * d (η x) i₀ := by
      apply Finset.sum_eq_single i₀
      · intro i _ hi
        rw [htail i hi, ← MvPowerSeries.substAlgHom_apply
          (padicVariableSubstitution_hasSubst p (q : ℤ_[p])), map_zero, zero_mul]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    rw [hsum] at hc
    rw [hrow, MvPowerSeries.smul_eq_C_mul, mul_one] at hc
    exact hc.symm
  have he := congrFun
    (freeProPMetabelianReducedFoxVector_conjugacy_eigenrelation p sourceData hbasis i₀
      η (q : ℤ_[p]) hη z h hz heigen) i₀
  change ρ h * d (η z) i₀ = (q : ℤ_[p]) • B at he
  rw [hfirst, MvPowerSeries.smul_eq_C_mul] at he
  have hcq : (MvPowerSeries.C (q : ℤ_[p]) :
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) ≠ 0 := by
    intro hzero
    have h := congrArg MvPowerSeries.constantCoeff hzero
    rw [MvPowerSeries.constantCoeff_C, map_zero] at h
    exact q.ne_zero h
  apply mul_left_cancel₀ hcq
  calc
    MvPowerSeries.C (q : ℤ_[p]) * (ρ h * MvPowerSeries.subst a B) =
        ρ h * (MvPowerSeries.subst a B * MvPowerSeries.C (q : ℤ_[p])) := by ring
    _ = MvPowerSeries.C (q : ℤ_[p]) * B := he

/-- The tame conjugacy criterion implies conjugacy in the free pro-p metabelian quotient. -/
theorem freeProPMetabelian_tame_conjugacy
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
    ∃ c : 𝓜, c * z * c⁻¹ = toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀) := by
  let x := toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)
  let d := freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
  let ρ := freeProPMetabelianReducedScalar p sourceData hbasis i₀
  let B := d z i₀
  have hs : freeProPMetabelianFoxScalar p sourceData hbasis z =
      freeProPMetabelianFoxScalar p sourceData hbasis x :=
    congrArg (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐) hab
  have hz : ρ z = 1 :=
    freeProPMetabelianReducedScalar_eq_one_of_scalar_eq_generator p sourceData hbasis i₀ z hs
  have htail := freeProPMetabelianReducedFoxVector_tail_eq_zero
    p sourceData hbasis i₀ η q hq hη hx z h hab heigen
  have hB : MvPowerSeries.constantCoeff B = 1 := by
    change MvPowerSeries.constantCoeff
      (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z i₀) = 1
    rw [constantCoeff_freeProPMetabelianReducedFoxVector, hab]
    have hc := congrArg
      (fun a : ULift.{u} (Fin r) → Multiplicative ℤ_[p] => (a i₀).toAdd)
      (freeProPChosenAbelianCoordinates_projection_generator p sourceData hbasis i₀)
    rw [Pi.mulSingle_eq_same, toAdd_ofAdd] at hc
    exact hc
  have htwist := freeProPMetabelianReducedFoxVector_first_eigenrelation
    p sourceData hbasis i₀ η q hη hx z h hz htail heigen
  rw [freeProPMetabelianReducedScalar_eq_monomial] at htwist
  let b : ULift.{u} (Fin r) → ULift.{u} (Multiplicative ℤ_[p]) :=
    fun i => ULift.up (Multiplicative.ofAdd (MvPowerSeries.coeff (Finsupp.single i 1) B))
  have hBmono : B = padicMonomial p b :=
    eq_padicMonomial_of_twisted_substitution_eq p q hq B hB _ htwist
  obtain ⟨c, hc⟩ := exists_freeProPMetabelianPowerSeriesScalar_eq_monomial
    p sourceData hbasis (b⁻¹)
  have hBfixed : MvPowerSeries.eraseVariable i₀ B = B :=
    MvPowerSeries.eraseVariable_idempotent i₀
      (freeProPMetabelianPowerSeriesVector p sourceData hbasis z i₀)
  have hcB : ρ c * B = 1 := by
    rw [freeProPMetabelianReducedScalar_apply, hc]
    calc
      MvPowerSeries.eraseVariable i₀ (padicMonomial p (b⁻¹)) * B =
          MvPowerSeries.eraseVariable i₀ (padicMonomial p (b⁻¹)) *
            MvPowerSeries.eraseVariable i₀ (padicMonomial p b) := by rw [← hBmono, hBfixed]
      _ = MvPowerSeries.eraseVariable i₀ (padicMonomial p (b⁻¹) * padicMonomial p b) :=
        (map_mul (MvPowerSeries.eraseVariable i₀) _ _).symm
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one, map_one]
  have hnormalized : d (c * z * c⁻¹) =
      Pi.single i₀ (1 : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) := by
    rw [ScalarCrossedHom.map_conj, freeProPMetabelianReducedScalar_conj, hz, one_smul,
      add_sub_cancel_left]
    funext j
    change ρ c * d z j = (Pi.single i₀ (1 : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
      ULift.{u} (Fin r) → MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) j
    by_cases hji : j = i₀
    · subst j
      rw [Pi.single_eq_same]
      exact hcB
    · rw [htail j hji, Pi.single_eq_of_ne hji, mul_zero]
  have hab' : freeProPMetabelianFoxScalar p sourceData hbasis (c * z * c⁻¹) =
      freeProPMetabelianFoxScalar p sourceData hbasis x :=
    (freeProPMetabelianFoxScalar_conj p sourceData hbasis c z).trans hs
  obtain ⟨k, _, hk⟩ := exists_freeProPMetabelian_conjugator_of_reduced_vector_eq
    p sourceData hbasis i₀ (c * z * c⁻¹) hab' hnormalized
  refine ⟨k * c, ?_⟩
  simpa only [mul_inv_rev, mul_assoc] using hk

/-- The tame conjugacy criterion for the original free pro-p metabelian group. -/
theorem freeProPMetabelian_tame_conjugacy_iff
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
    (z : 𝓜)
    (hab : freeProPMetabelianAbelianProjection p sourceData hbasis z =
      freeProPMetabelianAbelianProjection p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀))) :
    (∃ h : 𝓜, h * η z * h⁻¹ =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) z
        (Multiplicative.ofAdd (q : ℤ_[p]))) ↔
    ∃ c : 𝓜, c * z * c⁻¹ = toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀) := by
  constructor
  · rintro ⟨h, heigen⟩
    exact freeProPMetabelian_tame_conjugacy p sourceData hbasis i₀ η q hq hη hx z h hab heigen
  · rintro ⟨c, hc⟩
    let f : 𝓜 →ₜ* 𝓜 :=
      { toMonoidHom := (MulAut.conj c).toMonoidHom
        continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
    have hp := map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (freeProPMetabelian_hasOpenNormalBasis p sourceData) f z (q : ℤ_[p])
    change c * padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) z
      (Multiplicative.ofAdd (q : ℤ_[p])) * c⁻¹ =
        padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
          (c * z * c⁻¹) (Multiplicative.ofAdd (q : ℤ_[p])) at hp
    rw [hc] at hp
    have he := congrArg η hc
    rw [map_mul, map_mul, map_inv, hx] at he
    have he' := congrArg (fun t : 𝓜 => c⁻¹ * t * c) he
    rw [← hp] at he'
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at he'
    refine ⟨c⁻¹ * η c, ?_⟩
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using he'

end CrowellExactSequence
