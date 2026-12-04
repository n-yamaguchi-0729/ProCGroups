/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxPowerSeriesAction
public import Nyll.SchemeTheory.RingTheory.PowerSeries.PowerSeriesIdentityRigidity
public import Nyll.ProCGroups.FreeProC.ProPChosenGenerators

/-!
# Rigidity of an actual commuting IA endomorphism

An actual endomorphism of the free pro-p metabelian quotient which acts identically on
abelianization and commutes with an infinite-order scalar endomorphism is the identity. The
actual Fox chain rule supplies the full matrix commutation relation. This proves the final,
normalized step of IA rigidity; normalization of outer commutation is a separate step.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open scoped BigOperators

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis
local notation "V" => freeProPMetabelianPowerSeriesVector p sourceData hbasis
local notation "E" => freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis

local notation "x" => freeProPChosenMetabelianGenerator p sourceData hbasis

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- The actual basis generator has the standard coordinate vector in power series. -/
theorem freeProPMetabelianPowerSeriesVector_generator (i j : ULift.{u} (Fin r)) :
    V (x i) j = if i = j then 1 else 0 := by
  rw [freeProPMetabelianPowerSeriesVector, freeProPChosenMetabelianGenerator,
    freeProPMetabelianFoxVector_generator]
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same, map_one, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne (Ne.symm hij), map_zero, ite_eq_right hij]

/-- Exact commutation with an infinite scalar action forces an actual IA endomorphism
to be the identity. -/
theorem freeProPMetabelian_IA_eq_id_of_commute
    (φ ψ : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis φ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis ψ a = a)
    (hcomm : Function.Commute φ ψ) :
    ψ = ContinuousMonoidHom.id 𝓜 := by
  classical
  have hψpower (a : 𝓐) : freeProPMetabelianAbelianMap p sourceData hbasis ψ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (1 : ℤ_[p])) := by
    rw [hψ, padicPowerHom_one]
  have hsub1 (f : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
      MvPowerSeries.subst (padicVariableSubstitution p (1 : ℤ_[p])) f = f := by
    have ha : (padicVariableSubstitution p (1 : ℤ_[p]) :
        ULift.{u} (Fin r) → MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) =
        MvPowerSeries.X := by
      funext i
      rw [padicVariableSubstitution, padicVariablePower_one, add_sub_cancel_left]
    rw [ha, MvPowerSeries.subst_self]
    rfl
  let M : ULift.{u} (Fin r) → ULift.{u} (Fin r) →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun i j => V (φ (x i)) j
  let J : ULift.{u} (Fin r) → ULift.{u} (Fin r) →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun i j => V (ψ (x i)) j
  have hM (i j : ULift.{u} (Fin r)) :
      MvPowerSeries.constantCoeff (M i j) = if i = j then (q : ℤ_[p]) else 0 :=
    constantCoeff_freeProPMetabelianFoxJacobian p sourceData hbasis φ (q : ℤ_[p]) hφ i j
  have hJ (i j : ULift.{u} (Fin r)) :
      MvPowerSeries.constantCoeff (J i j) = if i = j then 1 else 0 :=
    constantCoeff_freeProPMetabelianFoxJacobian p sourceData hbasis ψ 1 hψpower i j
  have hmatrix (i j : ULift.{u} (Fin r)) :
      (∑ k, MvPowerSeries.subst (padicVariableSubstitution p (q : ℤ_[p])) (J i k) * M k j) =
        ∑ k, M i k * J k j := by
    calc
      _ = V (φ (ψ (x i))) j :=
        freeProPMetabelianPowerSeries_chainRule_subst p sourceData hbasis
          φ (q : ℤ_[p]) hφ (ψ (x i)) j
      _ = V (ψ (φ (x i))) j := congrArg (fun g : 𝓜 => V g j) (hcomm (x i))
      _ = ∑ k, M i k * J k j := by
        have h := freeProPMetabelianPowerSeries_chainRule_subst p sourceData hbasis
          ψ 1 hψpower (φ (x i)) j
        simp only [hsub1] at h
        exact h.symm
  have hid : ∀ i j, J i j = if i = j then 1 else 0 :=
    MvPowerSeries.matrix_eq_identity_of_semilinear_commutation
      (padicVariableSubstitution p (q : ℤ_[p]))
      (padicVariableSubstitution_hasSubst p (q : ℤ_[p]))
      (padicVariableSubstitution_constantCoeff p (q : ℤ_[p])) q hq
      (padicVariableSubstitution_linearPart p (q : ℤ_[p])) M hM J hJ hmatrix
  have hgen := freeProCChosenULiftFamilyOfBasisCard_image_generates_of_surjective
    sourceData hbasis (continuousToMaxSolvQuot sourceData.carrier 2)
    (continuousToMaxSolvQuot_surjective sourceData.carrier 2)
  apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates hgen
  rintro _ ⟨i, rfl⟩
  change ψ (x i) = x i
  apply freeProPMetabelianFoxVector_faithful p sourceData hbasis
  apply Prod.ext
  · funext j
    apply (E).symm.injective
    exact (hid i j).trans
      (freeProPMetabelianPowerSeriesVector_generator p sourceData hbasis i j).symm
  · change zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
        (freeProPMetabelianAbelianProjection p sourceData hbasis (ψ (x i))) =
      zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
        (freeProPMetabelianAbelianProjection p sourceData hbasis (x i))
    apply congrArg (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐)
    rw [← freeProPMetabelianAbelianMap_projection, hψ]

end CrowellExactSequence
