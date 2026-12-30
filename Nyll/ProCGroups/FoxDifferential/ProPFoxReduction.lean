/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxPowerSeriesAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicVariableReduction

/-!
# Actual Fox reduction and the conjugacy eigenrelation

Reduction at the distinguished variable is applied to the actual completed Fox differential.
Continuous p-adic powers and the original conjugacy equation then give the reduced
eigenrelation.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential.ScalarCrossedHom

open ProCGroups ProCGroups.ProC ProCGroups.Completion

universe u

/-- A continuous crossed homomorphism is p-adically linear on an element whose scalar is one. -/
theorem map_padicPower_of_scalar_eq_one
    (p : ℕ) [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [T2Space A] [Module ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    {scalar : G →* R} (d : ScalarCrossedHom scalar A) (hd : Continuous d)
    (g : G) (hg : scalar g = 1) (q : ℤ_[p]) :
    d (padicPowerHom p hG g (Multiplicative.ofAdd q)) = q • d g := by
  have heq : (fun z : ℤ_[p] => d (padicPowerHom p hG g (Multiplicative.ofAdd z))) =
      fun z => z • d g := by
    apply (PadicInt.denseRange_natCast (p := p)).equalizer
      (hd.comp ((padicPowerHom p hG g).continuous.comp continuous_ofAdd))
      (continuous_id.smul continuous_const)
    funext n
    change d (padicPowerHom p hG g (Multiplicative.ofAdd (n : ℤ_[p]))) =
      (n : ℤ_[p]) • d g
    have hn : padicPowerHom p hG g (Multiplicative.ofAdd (n : ℤ_[p])) = g ^ n := by
      simpa only [Int.cast_natCast, zpow_natCast] using padicPowerHom_int p hG g (n : ℤ)
    rw [hn, ScalarCrossedHom.map_pow, Nat.cast_smul_eq_nsmul]
    simp only [_root_.map_pow, hg, one_pow, one_smul, Finset.sum_const, Finset.card_range]
  exact congrFun heq q

end FoxDifferential.ScalarCrossedHom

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
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis

/-- The original coefficient ring reduced at one chosen Fox variable. -/
def freeProPMetabelianReductionCoeff (i₀ : ULift.{u} (Fin r)) :
    Λ →+* MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] :=
  (MvPowerSeries.eraseVariable i₀).comp
    (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm.toRingHom

/-- The reduced scalar still comes from the actual abelianized group element. -/
def freeProPMetabelianReducedScalar (i₀ : ULift.{u} (Fin r)) :
    𝓜 →* MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] :=
  (freeProPMetabelianReductionCoeff p sourceData hbasis i₀).toMonoidHom.comp
    (freeProPMetabelianFoxScalar p sourceData hbasis)

/-- The reduced actual Fox vector retains its crossed homomorphism law. -/
def freeProPMetabelianReducedFoxVector (i₀ : ULift.{u} (Fin r)) :
    ScalarCrossedHom (freeProPMetabelianReducedScalar p sourceData hbasis i₀)
      (ULift.{u} (Fin r) → MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) where
  toFun g j := freeProPMetabelianReductionCoeff p sourceData hbasis i₀ (D g j)
  map_mul' g h := by
    funext j
    change freeProPMetabelianReductionCoeff p sourceData hbasis i₀ (D (g * h) j) =
      freeProPMetabelianReductionCoeff p sourceData hbasis i₀ (D g j) +
        freeProPMetabelianReductionCoeff p sourceData hbasis i₀
          (freeProPMetabelianFoxScalar p sourceData hbasis g) *
        freeProPMetabelianReductionCoeff p sourceData hbasis i₀ (D h j)
    rw [ScalarCrossedHom.map_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]

/-- Coordinate evaluation of reduction agrees with the existing erasure map. -/
theorem freeProPMetabelianReducedFoxVector_apply
    (i₀ : ULift.{u} (Fin r)) (g : 𝓜) (j : ULift.{u} (Fin r)) :
    freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ g j =
      MvPowerSeries.eraseVariable i₀
        (freeProPMetabelianPowerSeriesVector p sourceData hbasis g j) := rfl

/-- Reduction of the actual scalar is computed through the original comparison. -/
theorem freeProPMetabelianReducedScalar_apply (i₀ : ULift.{u} (Fin r)) (g : 𝓜) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ g =
      MvPowerSeries.eraseVariable i₀
        ((freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
          (freeProPMetabelianFoxScalar p sourceData hbasis g)) := rfl

/-- The reduced Fox vector is continuous for the actual coefficient topology. -/
theorem continuous_freeProPMetabelianReducedFoxVector (i₀ : ULift.{u} (Fin r)) :
    Continuous (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀) := by
  apply continuous_pi
  intro j
  simp only [freeProPMetabelianReducedFoxVector_apply, freeProPMetabelianPowerSeriesVector]
  exact (MvPowerSeries.continuous_eraseVariable i₀).comp
    ((continuous_freeProPChosenCompletedPowerSeriesEquiv_symm p sourceData hbasis).comp
      ((continuous_apply j).comp (continuous_freeProPMetabelianFoxVector p sourceData hbasis)))

/-- The distinguished actual generator has trivial scalar after its variable is erased. -/
theorem freeProPMetabelianReducedScalar_generator (i₀ : ULift.{u} (Fin r)) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀)) = 1 := by
  rw [freeProPMetabelianReducedScalar_apply, freeProPChosenPowerSeriesInverse_generator,
    map_add, map_one, MvPowerSeries.eraseVariable_X, ite_eq_left rfl, add_zero]

/-- Equal actual abelian scalars inherit this trivial reduced scalar. -/
theorem freeProPMetabelianReducedScalar_eq_one_of_scalar_eq_generator
    (i₀ : ULift.{u} (Fin r)) (g : 𝓜)
    (hg : freeProPMetabelianFoxScalar p sourceData hbasis g =
      freeProPMetabelianFoxScalar p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i₀))) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ g = 1 := by
  have h := congrArg (freeProPMetabelianReductionCoeff p sourceData hbasis i₀) hg
  exact h.trans (freeProPMetabelianReducedScalar_generator p sourceData hbasis i₀)

/-- Conjugation preserves the reduced scalar, as it preserves the actual scalar. -/
theorem freeProPMetabelianReducedScalar_conj (i₀ : ULift.{u} (Fin r)) (h g : 𝓜) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ (h * g * h⁻¹) =
      freeProPMetabelianReducedScalar p sourceData hbasis i₀ g :=
  congrArg (freeProPMetabelianReductionCoeff p sourceData hbasis i₀)
    (freeProPMetabelianFoxScalar_conj p sourceData hbasis h g)

/-- Every finite-step solvable quotient of a profinite group is totally disconnected. -/
theorem totallyDisconnectedSpace_maxSolvQuot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (n : ℕ) : TotallyDisconnectedSpace (MaxSolvQuot G n) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop G n) (inferInstance : IsClosed (topDerivedTop G n : Set G))

attribute [local instance] totallyDisconnectedSpace_maxSolvQuot

attribute [local instance] totallyDisconnectedSpace_topologicalAbelianization

/-- The actual metabelian quotient inherits its original pro-p open normal basis. -/
theorem freeProPMetabelian_hasOpenNormalBasis :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) 𝓜 :=
  HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass
    (continuousToMaxSolvQuot sourceData.carrier 2)
    (continuousToMaxSolvQuot_surjective sourceData.carrier 2)

/-- Actual p-adic powering becomes scalar multiplication after reduction. -/
theorem freeProPMetabelianReducedFoxVector_padicPower
    (i₀ : ULift.{u} (Fin r)) (g : 𝓜)
    (hg : freeProPMetabelianReducedScalar p sourceData hbasis i₀ g = 1) (q : ℤ_[p]) :
    freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
      (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) g
        (Multiplicative.ofAdd q)) =
      q • freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ g :=
  ScalarCrossedHom.map_padicPower_of_scalar_eq_one p
    (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀)
    (continuous_freeProPMetabelianReducedFoxVector p sourceData hbasis i₀) g hg q

/-- The original scalar endomorphism preserves reduction through actual binomial substitution. -/
theorem freeProPMetabelianReducedScalar_endomorphism
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q)) (g : 𝓜) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ (η g) =
      MvPowerSeries.subst (padicVariableSubstitution p q)
        (freeProPMetabelianReducedScalar p sourceData hbasis i₀ g) := by
  have h := freeProPMetabelianPowerSeriesCoefficientMap_eq_subst
    p sourceData hbasis η q hη
    ((freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
      (freeProPMetabelianFoxScalar p sourceData hbasis g))
  rw [freeProPMetabelianPowerSeriesCoefficientMap_apply,
    RingEquiv.apply_symm_apply, freeProPMetabelianCoefficientMap_scalar] at h
  have he := congrArg (MvPowerSeries.eraseVariable i₀) h
  rw [eraseVariable_padicVariableSubstitution] at he
  exact he

/-- The original conjugacy equation gives the actual reduced Fox eigenrelation. -/
theorem freeProPMetabelianReducedFoxVector_conjugacy_eigenrelation
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (z h : 𝓜) (hz : freeProPMetabelianReducedScalar p sourceData hbasis i₀ z = 1)
    (heigen : h * η z * h⁻¹ =
      padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) z
        (Multiplicative.ofAdd q)) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ h •
        freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ (η z) =
      q • freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ z := by
  have hs : freeProPMetabelianReducedScalar p sourceData hbasis i₀ (η z) = 1 := by
    rw [freeProPMetabelianReducedScalar_endomorphism p sourceData hbasis i₀ η q hη,
      hz, ← MvPowerSeries.substAlgHom_apply (padicVariableSubstitution_hasSubst p q), map_one]
  have hd := congrArg (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀) heigen
  rw [ScalarCrossedHom.map_conj, freeProPMetabelianReducedScalar_conj, hs, one_smul,
    add_sub_cancel_left, freeProPMetabelianReducedFoxVector_padicPower p sourceData hbasis i₀ z hz]
    at hd
  exact hd

/-- The actual nonlinear Fox chain rule commutes with reduction at the distinguished variable. -/
theorem freeProPMetabelianReducedFoxVector_chainRule
    (i₀ : ULift.{u} (Fin r)) (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q)) (g : 𝓜) (j : ULift.{u} (Fin r)) :
    (∑ i : ULift.{u} (Fin r),
      MvPowerSeries.subst (padicVariableSubstitution p q)
          (freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ g i) *
        freeProPMetabelianReducedFoxVector p sourceData hbasis i₀
          (η (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j) =
      freeProPMetabelianReducedFoxVector p sourceData hbasis i₀ (η g) j := by
  have h := congrArg (MvPowerSeries.eraseVariable i₀)
    (freeProPMetabelianPowerSeries_chainRule_subst p sourceData hbasis η q hη g j)
  rw [map_sum] at h
  simp only [map_mul, eraseVariable_padicVariableSubstitution] at h
  exact h

end CrowellExactSequence
