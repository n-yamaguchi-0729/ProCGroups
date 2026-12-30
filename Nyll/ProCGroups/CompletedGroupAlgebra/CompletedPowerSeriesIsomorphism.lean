/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedCoefficientComparison
public import Nyll.ProCGroups.CompletedGroupAlgebra.UniversalProperty.CompletedAlgebraLift
public import Nyll.ProCGroups.CompletedGroupAlgebra.PowerSeriesMonomials
public import Nyll.ProCGroups.CompletedGroupAlgebra.InClassFunctoriality.Comparison

/-!
# Power-series coordinates for the actual free pro-p abelian group algebra

The binomial representation extends by the proved profinite algebra universal property. It
gives a continuous left inverse to evaluation; the independently proved surjectivity then
supplies the required ring isomorphism.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open MvPowerSeries.WithPiTopology

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable [Finite sourceData.basis]

local notation "𝓒" => FiniteGroupClass.pGroup p
local notation "Γ" => TopologicalAbelianization sourceData.carrier
local notation "𝓐" => ZCCompletedGroupAlgebra 𝓒 Γ
local notation "𝓑" => CompletedGroupAlgebraInClass 𝓒 ℤ_[p] Γ
local notation "𝓡" => MvPowerSeries sourceData.basis ℤ_[p]

local instance : CompactSpace 𝓡 :=
  inferInstanceAs (CompactSpace ((sourceData.basis →₀ ℕ) → ℤ_[p]))

local instance : TotallyDisconnectedSpace 𝓡 :=
  inferInstanceAs (TotallyDisconnectedSpace ((sourceData.basis →₀ ℕ) → ℤ_[p]))

/-- The actual free pro-p group-algebra evaluation has a continuous ring left inverse. -/
theorem exists_freeProPCompletedPowerSeriesLeftInverse :
    ∃ back : 𝓐 →+* 𝓡, Continuous back ∧
      Function.LeftInverse back (completedGroupAlgebraPowerSeriesEval Γ p
        (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier
          (sourceData.inclusion i))) := by
  let : Fintype sourceData.basis := Fintype.ofFinite sourceData.basis
  let : TotallyDisconnectedSpace Γ :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  let mk := Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  have hΓ : HasOpenNormalBasisInClass 𝓒 Γ :=
    HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass mk
      (Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
  obtain ⟨L, hLcont, hL⟩ := exists_continuous_completedGroupAlgebraLift ℤ_[p] Γ 𝓡
    (freeProPAbelianMonomial p sourceData).toMonoidHom
    (freeProPAbelianMonomial p sourceData).continuous
  let e := completedPadicZCEquiv p Γ
  let fromClass := completedGroupAlgebraFromInClassAlgHom (R := ℤ_[p]) (G := Γ)
    𝓒 (FiniteGroupClass.pGroup_formation p) hΓ
  let back : 𝓐 →+* 𝓡 := L.toRingHom.comp (fromClass.toRingHom.comp e.symm.toRingHom)
  have hback : Continuous back := hLcont.comp
    ((continuous_completedGroupAlgebraFromInClass (R := ℤ_[p]) (G := Γ)
      𝓒 (FiniteGroupClass.pGroup_formation p) hΓ).comp
      (continuous_completedPadicZCEquiv_symm p Γ))
  have hg (g : Γ) : back (zcGroupLike 𝓒 Γ g) = freeProPAbelianMonomial p sourceData g := by
    have he : e.symm (zcGroupLike 𝓒 Γ g) = completedGroupAlgebraOfInClass 𝓒 ℤ_[p] Γ g := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      exact (completedPadicToZC_of p Γ g).symm
    change L (fromClass (e.symm (zcGroupLike 𝓒 Γ g))) = _
    rw [he]
    exact (congrArg L (completedGroupAlgebraFromInClass_of (R := ℤ_[p]) (G := Γ)
      𝓒 (FiniteGroupClass.pGroup_formation p) hΓ g)).trans (hL g)
  have hc (a : ℤ_[p]) : back (padicCompletedGroupAlgebraCoeff Γ p a) = MvPowerSeries.C a := by
    have he : e.symm (padicCompletedGroupAlgebraCoeff Γ p a) = algebraMap ℤ_[p] 𝓑 a := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      exact (completedPadicToZC_algebraMap p Γ a).symm
    change L (fromClass (e.symm (padicCompletedGroupAlgebraCoeff Γ p a))) = _
    rw [he, fromClass.commutes, L.commutes]
    rfl
  let ev := completedGroupAlgebraPowerSeriesEval Γ p (fun i => mk (sourceData.inclusion i))
  let composite := back.comp ev
  have hconst (a : ℤ_[p]) : composite (MvPowerSeries.C a) = MvPowerSeries.C a := by
    change back (ev (MvPowerSeries.C a)) = _
    rw [completedGroupAlgebraPowerSeriesEval_C, hc]
  have hvar (i : sourceData.basis) : composite (MvPowerSeries.X i) = MvPowerSeries.X i := by
    change back (ev (MvPowerSeries.X i)) = _
    rw [completedGroupAlgebraPowerSeriesEval_X, map_sub, map_one, hg]
    have h := freeProPAbelianMonomial_basis p sourceData i
    change freeProPAbelianMonomial p sourceData (mk (sourceData.inclusion i)) =
      1 + MvPowerSeries.X i at h
    rw [h, add_sub_cancel_left]
  have hpoly (f : MvPolynomial sourceData.basis ℤ_[p]) : composite (f : 𝓡) = f := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hconst]
    | add a b ha hb => rw [MvPolynomial.coe_add, map_add, ha, hb]
    | mul_X a i ha => rw [MvPolynomial.coe_mul, map_mul, ha, MvPolynomial.coe_X, hvar]
  have heq : (composite : 𝓡 → 𝓡) = id :=
    MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries.equalizer
      (hback.comp (continuous_completedGroupAlgebraPowerSeriesEval Γ p _)) continuous_id
      (funext hpoly)
  exact ⟨back, hback, fun f => congrFun heq f⟩

/-- Evaluation into the actual free pro-p abelian group algebra is injective. -/
theorem freeProPCompletedPowerSeriesEval_injective :
    Function.Injective (completedGroupAlgebraPowerSeriesEval Γ p
      (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier
        (sourceData.inclusion i))) := by
  obtain ⟨back, _, hb⟩ := exists_freeProPCompletedPowerSeriesLeftInverse p sourceData
  exact hb.injective

/-- The required power-series isomorphism with the actual completed Fox coefficient algebra. -/
def freeProPCompletedPowerSeriesEquiv : 𝓡 ≃+* 𝓐 :=
  RingEquiv.ofBijective (completedGroupAlgebraPowerSeriesEval Γ p
    (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i)))
    ⟨freeProPCompletedPowerSeriesEval_injective p sourceData,
      freeProPAbelianPowerSeriesEval_surjective p sourceData⟩

/-- The actual power-series isomorphism has continuous inverse. -/
theorem continuous_freeProPCompletedPowerSeriesEquiv_symm :
    Continuous (freeProPCompletedPowerSeriesEquiv p sourceData).symm := by
  let e := (freeProPCompletedPowerSeriesEquiv p sourceData).toEquiv.toHomeomorphOfContinuousClosed
    (continuous_completedGroupAlgebraPowerSeriesEval Γ p _)
    (continuous_completedGroupAlgebraPowerSeriesEval Γ p _).isClosedMap
  exact e.continuous_invFun

end CompletedGroupAlgebra
