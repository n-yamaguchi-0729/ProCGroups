/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPIACommutingRigidity
public import Nyll.ProCGroups.FoxDifferential.ProPFoxFirstOrderConjugation

/-!
# The normalized actual IA commutator is trivial

After the chosen linear Fox coefficient is zero, commutation up to a power of the
distinguished generator contributes q c to that coefficient. The two actual chain rules have
identical remaining first-order terms. Thus c is zero and the actual commuting-IA rigidity
theorem applies.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open MvPowerSeries
open scoped BigOperators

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

/-- Zeroing the chosen coefficient kills the actual generator-power commutator
and forces the actual IA endomorphism to be identity. -/
theorem freeProPMetabelian_IA_eq_id_of_normalized_power_commutator
    (i j : ULift.{u} (Fin r)) (hij : i ≠ j)
    (φ ψ : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis φ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis ψ a = a)
    (hnorm : coeff (Finsupp.single i 1) (V (ψ (x j)) j) = 0)
    (c : ℤ_[p])
    (hcomm :
      let k := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (x i) (Multiplicative.ofAdd c)
      ∀ g : 𝓜, φ (ψ g) = k * ψ (φ g) * k⁻¹) :
    c = 0 ∧ ψ = ContinuousMonoidHom.id 𝓜 := by
  classical
  have hψpower (a : 𝓐) : freeProPMetabelianAbelianMap p sourceData hbasis ψ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (1 : ℤ_[p])) := by
    rw [hψ, padicPowerHom_one]
  have hsub1 (f : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
      subst (padicVariableSubstitution p (1 : ℤ_[p])) f = f := by
    have ha : (padicVariableSubstitution p (1 : ℤ_[p]) :
        ULift.{u} (Fin r) → MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) = X := by
      funext k
      rw [padicVariableSubstitution, padicVariablePower_one, add_sub_cancel_left]
    rw [ha, subst_self]
    rfl
  let M : ULift.{u} (Fin r) → ULift.{u} (Fin r) →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun k l => V (φ (x k)) l
  let J : ULift.{u} (Fin r) → ULift.{u} (Fin r) →
      MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := fun k l => V (ψ (x k)) l
  have hM (k l : ULift.{u} (Fin r)) :
      constantCoeff (M k l) = if k = l then (q : ℤ_[p]) else 0 :=
    constantCoeff_freeProPMetabelianFoxJacobian p sourceData hbasis φ (q : ℤ_[p]) hφ k l
  have hJ (k l : ULift.{u} (Fin r)) :
      constantCoeff (J k l) = if k = l then 1 else 0 :=
    constantCoeff_freeProPMetabelianFoxJacobian p sourceData hbasis ψ 1 hψpower k l
  have hJnorm : coeff (Finsupp.single i 1) (J j j) = 0 := hnorm
  have hL : coeff (Finsupp.single i 1) (M j j) =
      coeff (Finsupp.single i 1) (V (φ (ψ (x j))) j) := by
    have h := congrArg (coeff (Finsupp.single i 1))
      (freeProPMetabelianPowerSeries_chainRule_subst p sourceData hbasis
        φ (q : ℤ_[p]) hφ (ψ (x j)) j)
    change coeff (Finsupp.single i 1)
      (∑ k, subst (padicVariableSubstitution p (q : ℤ_[p])) (J j k) * M k j) = _ at h
    rw [coeff_single_padic_semilinear_matrix_action p (q : ℤ_[p]) M J hM hJ j j i,
      hJnorm, mul_zero, add_zero] at h
    exact h
  have hR : coeff (Finsupp.single i 1) (M j j) =
      coeff (Finsupp.single i 1) (V (ψ (φ (x j))) j) := by
    have h := freeProPMetabelianPowerSeries_chainRule_subst p sourceData hbasis
      ψ 1 hψpower (φ (x j)) j
    simp only [hsub1] at h
    have hc := congrArg (coeff (Finsupp.single i 1)) h
    change coeff (Finsupp.single i 1) (∑ k, M j k * J k j) = _ at hc
    rw [coeff_single_matrix_mul_of_scalar_constants (q : ℤ_[p]) M J hM hJ j j i,
      hJnorm, mul_zero, add_zero] at hc
    exact hc
  have hab : A (ψ (φ (x j))) =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData)
        (A (x j)) (Multiplicative.ofAdd (q : ℤ_[p])) := by
    rw [← freeProPMetabelianAbelianMap_projection, hψ,
      ← freeProPMetabelianAbelianMap_projection, hφ]
  have hc : c = 0 := by
    have h := congrArg (fun g : 𝓜 => coeff (Finsupp.single i 1) (V g j)) (hcomm (x j))
    rw [← hL, coeff_single_freeProPMetabelianPowerSeriesVector_conj_generator_power
      p sourceData hbasis i j hij (ψ (φ (x j))) (q : ℤ_[p]) c hab, ← hR] at h
    have hz : (q : ℤ_[p]) * c = 0 := by
      have h' : coeff (Finsupp.single i 1) (M j j) + 0 =
          coeff (Finsupp.single i 1) (M j j) + (q : ℤ_[p]) * c := by
        simpa only [add_zero] using h
      exact (add_left_cancel h').symm
    exact (mul_eq_zero.mp hz).resolve_left q.ne_zero
  have hcommute : Function.Commute φ ψ := by
    intro g
    simpa only [hc, ofAdd_zero, map_one, one_mul, inv_one, mul_one] using hcomm g
  exact ⟨hc, freeProPMetabelian_IA_eq_id_of_commute p sourceData hbasis
    φ ψ q hq hφ hψ hcommute⟩

end CrowellExactSequence
