/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPConjugacy
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPIARigidity

/-!
# Conjugacy and IA rigidity for an actual marked free pro-p basis

The free family is already a family in the original group. Packaging it keeps the carrier
and both original quotients definitionally unchanged. The hypotheses use the original
abelian projection, not a Fox-coordinate model or an unproved comparison. Curve inertia
bases constructed in `CurveInertiaFreeBasis` therefore apply directly to these theorems.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients CrowellExactSequence

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} {μ : I → P}

/-- Package a proved free family on its original carrier, preserving that carrier definitionally. -/
abbrev actualFreeProPBasisData
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
      (C := FiniteGroupClass.pGroup p) I P μ) :
    EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} (FiniteGroupClass.pGroup p) where
  basis := I
  carrier := ⟨ProfiniteGrp.of P, hμ.hasOpenNormalBasisInClass⟩
  inclusion := μ
  isEpimorphicallyFree := hμ

variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)
variable {r : ℕ} (hcard : Cardinal.mk I = r)

local notation "𝓜" => MaxSolvQuot P 2
local notation "A" => metabelianAbelianProjection P
local notation "hM" => metabelian_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass
local notation "S" => actualFreeProPBasisData hμ

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (inferInstance : IsClosed (topDerivedTop P 2 : Set P))

local instance : TotallyDisconnectedSpace (TopologicalAbelianization P) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

/-- The packaged Fox abelian projection is exactly the original quotient projection. -/
theorem actualFreeProPBasis_abelianProjection :
    freeProPMetabelianAbelianProjection p S hcard = A := by
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop P 2) z
  rfl

/-- A scalar relation on the original projection supplies the induced abelian action. -/
theorem actualFreeProPBasis_scalar_action
    (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ g : 𝓜, A (η g) = padicPowerHom p hA (A g) (Multiplicative.ofAdd q)) :
    ∀ a : TopologicalAbelianization P,
      freeProPMetabelianAbelianMap p S hcard η a =
        padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p S) a
          (Multiplicative.ofAdd q) := by
  intro a
  obtain ⟨g, rfl⟩ := metabelianAbelianProjection_surjective P a
  rw [← actualFreeProPBasis_abelianProjection hμ hcard,
    freeProPMetabelianAbelianMap_projection,
    actualFreeProPBasis_abelianProjection hμ hcard]
  exact hη g

include hcard in
/-- The tame conjugacy criterion for any marked element of the original finite free basis. -/
theorem actualFreeProPBasis_tame_conjugacy_iff
    (i : I) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hη : ∀ g : 𝓜,
      A (η g) = padicPowerHom p hA (A g) (Multiplicative.ofAdd (q : ℤ_[p])))
    (hx : η (toMaxSolvQuot P 2 (μ i)) =
      padicPowerHom p hM (toMaxSolvQuot P 2 (μ i))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (z : 𝓜) (hab : A z = A (toMaxSolvQuot P 2 (μ i))) :
    (∃ h : 𝓜, h * η z * h⁻¹ =
      padicPowerHom p hM z (Multiplicative.ofAdd (q : ℤ_[p]))) ↔
      ∃ c : 𝓜, c * z * c⁻¹ = toMaxSolvQuot P 2 (μ i) := by
  let k : ULift.{u} (Fin r) := ULift.up (freeProCChosenBasisEquivOfBasisCard S hcard i)
  have hk : freeProCChosenULiftFamilyOfBasisCard S hcard k = μ i := by
    change μ ((freeProCChosenBasisEquivOfBasisCard S hcard).symm
      (freeProCChosenBasisEquivOfBasisCard S hcard i)) = μ i
    rw [Equiv.symm_apply_apply]
  have he := freeProPMetabelian_tame_conjugacy_iff p S hcard k η q hq
    (actualFreeProPBasis_scalar_action hμ hcard η (q : ℤ_[p]) hη)
    (by simpa only [hk] using hx) z
    (by simpa only [hk, actualFreeProPBasis_abelianProjection hμ hcard] using hab)
  simpa only [hk] using he

include hcard in
/-- IA rigidity for the original metabelian group and a marked element of its actual free basis. -/
theorem actualFreeProPBasis_IA_is_inner
    (hr : 2 ≤ r) (i : I) (φ ψ : 𝓜 →ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ g : 𝓜,
      A (φ g) = padicPowerHom p hA (A g) (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ g : 𝓜, A (ψ g) = A g)
    (hx : φ (toMaxSolvQuot P 2 (μ i)) =
      padicPowerHom p hM (toMaxSolvQuot P 2 (μ i))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (houter : ∃ k : 𝓜, ∀ g : 𝓜, φ (ψ g) = k * ψ (φ g) * k⁻¹) :
    ∃ d : 𝓜, ∀ g : 𝓜, ψ g = d * g * d⁻¹ := by
  let k : ULift.{u} (Fin r) := ULift.up (freeProCChosenBasisEquivOfBasisCard S hcard i)
  have hk : freeProPChosenMetabelianGenerator p S hcard k =
      toMaxSolvQuot P 2 (μ i) := by
    change toMaxSolvQuot P 2 (μ ((freeProCChosenBasisEquivOfBasisCard S hcard).symm
      (freeProCChosenBasisEquivOfBasisCard S hcard i))) = toMaxSolvQuot P 2 (μ i)
    rw [Equiv.symm_apply_apply]
  have hψab (a : TopologicalAbelianization P) :
      freeProPMetabelianAbelianMap p S hcard ψ a = a := by
    obtain ⟨g, rfl⟩ := metabelianAbelianProjection_surjective P a
    rw [← actualFreeProPBasis_abelianProjection hμ hcard,
      freeProPMetabelianAbelianMap_projection,
      actualFreeProPBasis_abelianProjection hμ hcard]
    exact hψ g
  exact freeProPMetabelian_IA_is_inner_of_outer_commutation p S hcard hr k φ ψ q hq
    (actualFreeProPBasis_scalar_action hμ hcard φ (q : ℤ_[p]) hφ) hψab
    (by simpa only [hk] using hx) houter

end ProCGroups.FreeProC
