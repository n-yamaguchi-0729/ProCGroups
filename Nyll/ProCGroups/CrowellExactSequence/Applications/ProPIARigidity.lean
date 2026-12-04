/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPGeneratorNormalization
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPIANormalizedCommutator
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPGeneratorCentralizer
public import Nyll.ProCGroups.Completion.PadicPowerCommute
public import Mathlib.Tactic.Group

/-!
# Actual IA rigidity under outer commutation

The rigidity criterion applies to the original free pro-p metabelian quotient. Outer
commutation is expressed by its actual inner-conjugator witness. The chosen generator is
fixed by the proved conjugacy theorem; one actual generator-power conjugation removes the
selected linear term. The proved centralizer and first-order comparison then give exact
commutation and identity. No unproved centralizer input is assumed.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open MvPowerSeries

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "A" => freeProPMetabelianAbelianProjection p sourceData hbasis
local notation "V" => freeProPMetabelianPowerSeriesVector p sourceData hbasis
local notation "x" => freeProPChosenMetabelianGenerator p sourceData hbasis

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- An actual IA endomorphism whose outer class commutes with the given infinite scalar
action is inner. The outer commutation hypothesis uses its actual conjugator witness. -/
theorem freeProPMetabelian_IA_is_inner_of_outer_commutation
    (hr : 2 ≤ r) (i : ULift.{u} (Fin r))
    (φ ψ : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis φ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis ψ a = a)
    (hx : φ (x i) = padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd (q : ℤ_[p])))
    (houter : ∃ k : 𝓜, ∀ g : 𝓜, φ (ψ g) = k * ψ (φ g) * k⁻¹) :
    ∃ d : 𝓜, ∀ g : 𝓜, ψ g = d * g * d⁻¹ := by
  classical
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card
    (α := ULift.{u} (Fin r))
    (by simpa only [Fintype.card_ulift, Fintype.card_fin] using (show 1 < r from hr)) i
  have hij : i ≠ j := Ne.symm hji
  obtain ⟨k, hcomm⟩ := houter
  obtain ⟨c, hc⟩ := exists_freeProPMetabelian_IA_generator_conjugator p sourceData hbasis
    i φ ψ q hq hφ hψ hx k hcomm
  let ψ₁ : 𝓜 →ₜ* 𝓜 := ContinuousMonoidHom.conjugateOutput c ψ
  have hfix₁ : ψ₁ (x i) = x i := hc
  have hψ₁ (a : 𝓐) : freeProPMetabelianAbelianMap p sourceData hbasis ψ₁ a = a := by
    change freeProPMetabelianAbelianMap p sourceData hbasis
      (ContinuousMonoidHom.conjugateOutput c ψ) a = a
    rw [freeProPMetabelianAbelianMap_conjugateOutput, hψ]
  let k₁ : 𝓜 := φ c * k * c⁻¹
  have hcomm₁ (g : 𝓜) : φ (ψ₁ g) = k₁ * ψ₁ (φ g) * k₁⁻¹ :=
    ContinuousMonoidHom.conjugateOutput_commutation φ ψ k c hcomm g
  let b : ℤ_[p] := -coeff (Finsupp.single i 1) (V (ψ₁ (x j)) j)
  let t : 𝓜 := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (x i) (Multiplicative.ofAdd b)
  let ψ₂ : 𝓜 →ₜ* 𝓜 := ContinuousMonoidHom.conjugateOutput t ψ₁
  have hψ₂ (a : 𝓐) : freeProPMetabelianAbelianMap p sourceData hbasis ψ₂ a = a := by
    change freeProPMetabelianAbelianMap p sourceData hbasis
      (ContinuousMonoidHom.conjugateOutput t ψ₁) a = a
    rw [freeProPMetabelianAbelianMap_conjugateOutput, hψ₁]
  have ht : Commute t (x i) :=
    (commute_padicPowerHom_right p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (x i) (Commute.refl _) b).symm
  have hfix₂ : ψ₂ (x i) = x i := by
    change ContinuousMonoidHom.conjugateOutput t ψ₁ (x i) = x i
    rw [ContinuousMonoidHom.conjugateOutput_apply, hfix₁, ht.eq,
      mul_assoc, mul_inv_cancel, mul_one]
  have habj : A (ψ₁ (x j)) =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData)
        (A (x j)) (Multiplicative.ofAdd (1 : ℤ_[p])) := by
    rw [padicPowerHom_one, ← freeProPMetabelianAbelianMap_projection, hψ₁]
  have hnorm : coeff (Finsupp.single i 1) (V (ψ₂ (x j)) j) = 0 := by
    change coeff (Finsupp.single i 1)
      (V (ContinuousMonoidHom.conjugateOutput t ψ₁ (x j)) j) = 0
    rw [ContinuousMonoidHom.conjugateOutput_apply]
    have h := coeff_single_freeProPMetabelianPowerSeriesVector_conj_generator_power
      p sourceData hbasis i j hij (ψ₁ (x j)) 1 b habj
    calc
      _ = coeff (Finsupp.single i 1) (V (ψ₁ (x j)) j) + 1 * b := h
      _ = 0 := by
        rw [one_mul]
        exact add_neg_cancel (coeff (Finsupp.single i 1) (V (ψ₁ (x j)) j))
  let k₂ : 𝓜 := φ t * k₁ * t⁻¹
  have hcomm₂ (g : 𝓜) : φ (ψ₂ g) = k₂ * ψ₂ (φ g) * k₂⁻¹ :=
    ContinuousMonoidHom.conjugateOutput_commutation φ ψ₁ k₁ t hcomm₁ g
  have hpower : ψ₂
      (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (x i) (Multiplicative.ofAdd (q : ℤ_[p]))) =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (x i) (Multiplicative.ofAdd (q : ℤ_[p])) := by
    rw [map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (freeProPMetabelian_hasOpenNormalBasis p sourceData) ψ₂, hfix₂]
  have hcentral : Commute k₂
      (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (x i) (Multiplicative.ofAdd (q : ℤ_[p]))) := by
    let P := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd (q : ℤ_[p]))
    have h := hcomm₂ (x i)
    rw [hfix₂, hx, hpower] at h
    change P = k₂ * P * k₂⁻¹ at h
    change k₂ * P = P * k₂
    calc
      k₂ * P = (k₂ * P * k₂⁻¹) * k₂ := by group
      _ = P * k₂ := by rw [← h]
  have hcentral₁ : Commute k₂ (x i) :=
    (commute_padicPowerHom_unit_iff p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      k₂ (x i) q).mp hcentral
  obtain ⟨c₂, hc₂⟩ := exists_padicPower_eq_of_commute_freeProPMetabelian_generator
    p sourceData hbasis i k₂ hcentral₁
  have hpowercomm :
      let t₂ := padicPowerHom p
        (freeProPMetabelian_hasOpenNormalBasis p sourceData) (x i) (Multiplicative.ofAdd c₂)
      ∀ g : 𝓜, φ (ψ₂ g) = t₂ * ψ₂ (φ g) * t₂⁻¹ := by
    intro t₂ g
    simpa only [hc₂] using hcomm₂ g
  have hidentity : ψ₂ = ContinuousMonoidHom.id 𝓜 :=
    (freeProPMetabelian_IA_eq_id_of_normalized_power_commutator p sourceData hbasis
      i j hij φ ψ₂ q hq hφ hψ₂ hnorm c₂ hpowercomm).2
  refine ⟨(t * c)⁻¹, ?_⟩
  intro g
  have htotal : (t * c) * ψ g * (t * c)⁻¹ = g := by
    have hc := DFunLike.congr_fun
      (ContinuousMonoidHom.conjugateOutput_conjugateOutput t c ψ) g
    change ψ₂ g = (t * c) * ψ g * (t * c)⁻¹ at hc
    exact hc.symm.trans (DFunLike.congr_fun hidentity g)
  calc
    ψ g = (t * c)⁻¹ * ((t * c) * ψ g * (t * c)⁻¹) * (t * c) := by group
    _ = (t * c)⁻¹ * g * (t * c) := congrArg (fun z : 𝓜 => (t * c)⁻¹ * z * (t * c)) htotal
    _ = (t * c)⁻¹ * g * ((t * c)⁻¹)⁻¹ := by rw [inv_inv]

end CrowellExactSequence
