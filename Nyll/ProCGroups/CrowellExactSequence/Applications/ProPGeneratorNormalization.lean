/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPConjugacy

/-!
# Inner normalization of an actual IA endomorphism

Commutation up to an actual inner automorphism supplies the tame conjugacy relation for the
image of a distinguished generator. The proved conjugacy criterion then gives a continuous
inner adjustment fixing that generator, while retaining the actual identity action on
abelianization.
-/

@[expose] public section

namespace ContinuousMonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Conjugate the output of a continuous homomorphism by one actual target-group element. -/
def conjugateOutput (c : H) (f : G →ₜ* H) : G →ₜ* H where
  toMonoidHom := (MulAut.conj c).toMonoidHom.comp f.toMonoidHom
  continuous_toFun := (continuous_const.mul f.continuous).mul continuous_const

/-- The inner adjustment has its original group-theoretic formula. -/
theorem conjugateOutput_apply (c : H) (f : G →ₜ* H) (g : G) :
    conjugateOutput c f g = c * f g * c⁻¹ := rfl

/-- Two successive inner adjustments are the adjustment by the product. -/
theorem conjugateOutput_conjugateOutput (k c : H) (f : G →ₜ* H) :
    conjugateOutput k (conjugateOutput c f) = conjugateOutput (k * c) f := by
  apply ContinuousMonoidHom.ext
  intro g
  simp only [conjugateOutput_apply, mul_inv_rev, mul_assoc]

/-- Inner adjustment preserves a commutation relation with its explicitly transformed conjugator. -/
theorem conjugateOutput_commutation [IsTopologicalGroup G]
    (φ ψ : G →ₜ* G) (k c : G)
    (hcomm : ∀ g : G, φ (ψ g) = k * ψ (φ g) * k⁻¹) (g : G) :
    φ (conjugateOutput c ψ g) =
      (φ c * k * c⁻¹) * conjugateOutput c ψ (φ g) * (φ c * k * c⁻¹)⁻¹ := by
  rw [conjugateOutput_apply, map_mul, map_mul, map_inv, hcomm, conjugateOutput_apply]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end ContinuousMonoidHom

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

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

/-- Actual abelianization is unchanged by an inner adjustment of the original endomorphism. -/
theorem freeProPMetabelianAbelianMap_conjugateOutput (c : 𝓜) (ψ : 𝓜 →ₜ* 𝓜) :
    freeProPMetabelianAbelianMap p sourceData hbasis (ContinuousMonoidHom.conjugateOutput c ψ) =
      freeProPMetabelianAbelianMap p sourceData hbasis ψ := by
  apply Abelian.TopologicalAbelianization.hom_ext
  intro g
  let a := freeProPMetabelianAbelianProjection p sourceData hbasis
  change a (c * ψ (toMaxSolvQuot sourceData.carrier 2 g) * c⁻¹) =
    a (ψ (toMaxSolvQuot sourceData.carrier 2 g))
  rw [map_mul, map_mul, map_inv, mul_comm (a c), mul_assoc, mul_inv_cancel, mul_one]

/-- An actual IA endomorphism commuting with a tame endomorphism up to inner conjugation
sends the distinguished generator to an actual conjugate. -/
theorem exists_freeProPMetabelian_IA_generator_conjugator
    (i₀ : ULift.{u} (Fin r)) (φ ψ : 𝓜 →ₜ* 𝓜)
    (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis φ a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis ψ a = a)
    (hx : φ (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (k : 𝓜) (hcomm : ∀ g : 𝓜, φ (ψ g) = k * ψ (φ g) * k⁻¹) :
    ∃ c : 𝓜, ContinuousMonoidHom.conjugateOutput c ψ
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) =
      toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀) := by
  let x := toMaxSolvQuot sourceData.carrier 2
    (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)
  have hab : freeProPMetabelianAbelianProjection p sourceData hbasis (ψ x) =
      freeProPMetabelianAbelianProjection p sourceData hbasis x := by
    rw [← freeProPMetabelianAbelianMap_projection, hψ]
  have hp := map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (freeProPMetabelian_hasOpenNormalBasis p sourceData) ψ x (q : ℤ_[p])
  have heigen : k⁻¹ * φ (ψ x) * (k⁻¹)⁻¹ =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) (ψ x)
        (Multiplicative.ofAdd (q : ℤ_[p])) := by
    rw [hcomm, hx, hp, inv_inv]
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  exact freeProPMetabelian_tame_conjugacy p sourceData hbasis i₀ φ q hq hφ hx
    (ψ x) k⁻¹ hab heigen

end CrowellExactSequence
