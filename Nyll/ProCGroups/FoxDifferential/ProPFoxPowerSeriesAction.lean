/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.FoxAugmentation
public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicNonlinearSubstitution
public import Nyll.SchemeTheory.RingTheory.PowerSeries.ContinuousPowerSeriesSubstitution

/-!
# The actual Fox action in nonlinear power-series coordinates

The existing completed-algebra comparison transports the actual Fox chain rule. Scalar
powering on the actual abelianization induces the binomial substitution `(1 + X i)^q - 1`,
as follows from continuity and density of natural p-adic exponents, and then density of
polynomials.
-/

@[expose] public section

noncomputable section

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
local notation "s" => freeProPMetabelianFoxScalar p sourceData hbasis
local notation "E" => freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis

/-- The chosen power-series comparison sends constants to the original coefficient map. -/
theorem freeProPChosenCompletedPowerSeriesEquiv_C (a : ℤ_[p]) :
    E (MvPowerSeries.C a) = padicCompletedGroupAlgebraCoeff 𝓐 p a := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  change completedGroupAlgebraPowerSeriesEval 𝓐 p
    (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i))
    (MvPowerSeries.rename (freeProPChosenFoxIndexEquiv p sourceData hbasis)
      (MvPowerSeries.C a)) = _
  rw [MvPowerSeries.rename_C, completedGroupAlgebraPowerSeriesEval_C]

/-- Every chosen variable is the actual group-like generator minus one. -/
theorem freeProPChosenCompletedPowerSeriesEquiv_X (i : ULift.{u} (Fin r)) :
    E (MvPowerSeries.X i) =
      s (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)) - 1 := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  change completedGroupAlgebraPowerSeriesEval 𝓐 p
    (fun j => Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion j))
    (MvPowerSeries.rename (freeProPChosenFoxIndexEquiv p sourceData hbasis)
      (MvPowerSeries.X i)) = _
  rw [MvPowerSeries.rename_X, completedGroupAlgebraPowerSeriesEval_X]
  rfl

/-- The reindexed completed-algebra comparison is continuous. -/
theorem continuous_freeProPChosenCompletedPowerSeriesEquiv : Continuous E := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  change Continuous (fun f => completedGroupAlgebraPowerSeriesEval 𝓐 p
    (fun i => Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i))
    (MvPowerSeries.rename (freeProPChosenFoxIndexEquiv p sourceData hbasis) f))
  exact (continuous_completedGroupAlgebraPowerSeriesEval 𝓐 p _).comp
    (continuous_powerSeriesRename (freeProPChosenFoxIndexEquiv p sourceData hbasis))

/-- Its inverse is continuous for the actual p-adic coefficient topology. -/
theorem continuous_freeProPChosenCompletedPowerSeriesEquiv_symm :
    Continuous (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  change Continuous (fun a : Λ =>
    MvPowerSeries.rename (freeProPChosenFoxIndexEquiv p sourceData hbasis).symm
      ((CompletedGroupAlgebra.freeProPCompletedPowerSeriesEquiv p sourceData).symm a))
  exact (continuous_powerSeriesRename
    (freeProPChosenFoxIndexEquiv p sourceData hbasis).symm).comp
      (CompletedGroupAlgebra.continuous_freeProPCompletedPowerSeriesEquiv_symm p sourceData)

/-- The inverse comparison sends the actual generator scalar to its formal unit. -/
theorem freeProPChosenPowerSeriesInverse_generator (i : ULift.{u} (Fin r)) :
    (E).symm (s (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) =
      1 + MvPowerSeries.X i := by
  apply (E).injective
  rw [RingEquiv.apply_symm_apply, map_add, map_one,
    freeProPChosenCompletedPowerSeriesEquiv_X, ← add_sub_assoc, add_sub_cancel_left]

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- Actual p-adic powers of a chosen abelian generator become the actual binomial series. -/
theorem freeProPChosenPowerSeriesInverse_padicPower
    (i : ULift.{u} (Fin r)) (q : ℤ_[p]) :
    (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
      (padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData)
        (freeProPMetabelianAbelianProjection p sourceData hbasis
          (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)))
        (Multiplicative.ofAdd q))) =
      padicVariablePower p i (Multiplicative.ofAdd q) := by
  let x := freeProPMetabelianAbelianProjection p sourceData hbasis
    (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))
  let power := padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) x
  have heq : (fun z : ℤ_[p] =>
      (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐 (power (Multiplicative.ofAdd z)))) =
      fun z => padicVariablePower p i (Multiplicative.ofAdd z) := by
    apply (PadicInt.denseRange_natCast (p := p)).equalizer
      ((continuous_freeProPChosenCompletedPowerSeriesEquiv_symm p sourceData hbasis).comp
        ((continuous_zcGroupLike (C := FiniteGroupClass.pGroup p) (G := 𝓐)).comp
          (power.continuous.comp continuous_ofAdd)))
      ((padicVariablePower p i).continuous.comp continuous_ofAdd)
    funext n
    change (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
      (power (Multiplicative.ofAdd (n : ℤ_[p])))) =
        padicVariablePower p i (Multiplicative.ofAdd (n : ℤ_[p]))
    have hn : power (Multiplicative.ofAdd (n : ℤ_[p])) = x ^ n := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        padicPowerHom_int p (freeProPAbelian_hasOpenNormalBasis p sourceData) x (n : ℤ)
    have he : Multiplicative.ofAdd (n : ℤ_[p]) =
        (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      apply Multiplicative.ext
      change (n : ℤ_[p]) = n • (1 : ℤ_[p])
      rw [nsmul_eq_mul, mul_one]
    rw [hn, map_pow, map_pow]
    change ((E).symm (s (toMaxSolvQuot sourceData.carrier 2
      (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)))) ^ n = _
    rw [freeProPChosenPowerSeriesInverse_generator, he, map_pow, padicVariablePower_one]
  exact congrFun heq q

/-- The coefficient action transported through the actual completed-algebra comparison. -/
def freeProPMetabelianPowerSeriesCoefficientMap (η : 𝓜 →ₜ* 𝓜) :
    MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] →+* MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] :=
  (E).symm.toRingHom.comp
    ((freeProPMetabelianCoefficientMap p sourceData hbasis η).comp (E).toRingHom)

/-- Evaluation of the transported actual coefficient action. -/
theorem freeProPMetabelianPowerSeriesCoefficientMap_apply (η : 𝓜 →ₜ* 𝓜)
    (f : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
    freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η f =
      (E).symm (freeProPMetabelianCoefficientMap p sourceData hbasis η (E f)) := rfl

/-- The transported coefficient action keeps the original p-adic coefficient topology. -/
theorem continuous_freeProPMetabelianPowerSeriesCoefficientMap (η : 𝓜 →ₜ* 𝓜) :
    Continuous (freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η) :=
  (continuous_freeProPChosenCompletedPowerSeriesEquiv_symm p sourceData hbasis).comp
    ((continuous_zcCompletedGroupAlgebraMap (FiniteGroupClass.pGroup p)
      (FiniteGroupClass.pGroup_fullFormation p).hereditary
      (freeProPMetabelianAbelianMap p sourceData hbasis η)).comp
      (continuous_freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis))

/-- Continuity forces the transported coefficient action to fix every p-adic constant. -/
theorem freeProPMetabelianPowerSeriesCoefficientMap_C (η : 𝓜 →ₜ* 𝓜) (a : ℤ_[p]) :
    freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η (MvPowerSeries.C a) =
      MvPowerSeries.C a := by
  let ψ := freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η
  have heq : (fun z : ℤ_[p] => ψ (MvPowerSeries.C z)) = fun z => MvPowerSeries.C z := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((continuous_freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η).comp
        MvPowerSeries.WithPiTopology.continuous_C)
      MvPowerSeries.WithPiTopology.continuous_C
    funext n
    change ψ (MvPowerSeries.C (n : ℤ_[p])) = MvPowerSeries.C (n : ℤ_[p])
    simp only [map_intCast]
  exact congrFun heq a

/-- Scalar powering on the original abelianization gives the actual binomial variable action. -/
theorem freeProPMetabelianPowerSeriesCoefficientMap_X
    (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (i : ULift.{u} (Fin r)) :
    freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η (MvPowerSeries.X i) =
      padicVariableSubstitution p q i := by
  rw [freeProPMetabelianPowerSeriesCoefficientMap_apply,
    freeProPChosenCompletedPowerSeriesEquiv_X, map_sub, map_one,
    freeProPMetabelianCoefficientMap_scalar, map_sub, map_one]
  change (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
    (freeProPMetabelianAbelianProjection p sourceData hbasis
      (η (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))))) - 1 = _
  rw [← freeProPMetabelianAbelianMap_projection, hη,
    freeProPChosenPowerSeriesInverse_padicPower]
  rfl

/-- The original completed coefficient action is exactly nonlinear binomial substitution. -/
theorem freeProPMetabelianPowerSeriesCoefficientMap_eq_subst
    (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (f : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) :
    freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η f =
      MvPowerSeries.subst (padicVariableSubstitution p q) f := by
  let ψ := freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η
  have hsub := padicVariableSubstitution_hasSubst (I := ULift.{u} (Fin r)) p q
  have hpoly (a : MvPolynomial (ULift.{u} (Fin r)) ℤ_[p]) :
      ψ (a : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) =
        MvPowerSeries.subst (padicVariableSubstitution p q)
          (a : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p]) := by
    induction a using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.coe_C, freeProPMetabelianPowerSeriesCoefficientMap_C,
          MvPowerSeries.subst_C]
    | add a b ha hb =>
        rw [MvPolynomial.coe_add, map_add, MvPowerSeries.subst_add hsub, ha, hb]
    | mul_X a i ha =>
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
          MvPowerSeries.subst_mul hsub, ha,
          freeProPMetabelianPowerSeriesCoefficientMap_X p sourceData hbasis η q hη,
          MvPowerSeries.subst_X hsub]
  have heq : (ψ : MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] → _) =
      MvPowerSeries.subst (padicVariableSubstitution p q) :=
    MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries.equalizer
      (continuous_freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η)
      (MvPowerSeries.continuous_subst_withPiTopology _ hsub) (funext hpoly)
  exact congrFun heq f

/-- The Fox vector expressed in the actual power-series coordinate ring. -/
def freeProPMetabelianPowerSeriesVector (g : 𝓜) (i : ULift.{u} (Fin r)) :
    MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] := (E).symm (D g i)

/-- The already proved actual Fox chain rule transports to power-series coordinates. -/
theorem freeProPMetabelianPowerSeries_chainRule (η : 𝓜 →ₜ* 𝓜) (g : 𝓜)
    (j : ULift.{u} (Fin r)) :
    (∑ i : ULift.{u} (Fin r),
      freeProPMetabelianPowerSeriesCoefficientMap p sourceData hbasis η
          (freeProPMetabelianPowerSeriesVector p sourceData hbasis g i) *
        freeProPMetabelianPowerSeriesVector p sourceData hbasis
          (η (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j) =
      freeProPMetabelianPowerSeriesVector p sourceData hbasis (η g) j := by
  simp only [freeProPMetabelianPowerSeriesVector,
    freeProPMetabelianPowerSeriesCoefficientMap_apply, RingEquiv.apply_symm_apply]
  have h := congrArg (fun v : ULift.{u} (Fin r) → Λ => (E).symm (v j))
    (freeProPMetabelianFoxAction_vector p sourceData hbasis η g)
  rw [freeProPMetabelianFoxAction_apply, map_sum] at h
  simp only [map_mul] at h
  exact h

/-- The actual chain rule has exactly the nonlinear substitution on the Fox power series. -/
theorem freeProPMetabelianPowerSeries_chainRule_subst
    (η : 𝓜 →ₜ* 𝓜) (q : ℤ_[p])
    (hη : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis η a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd q))
    (g : 𝓜) (j : ULift.{u} (Fin r)) :
    (∑ i : ULift.{u} (Fin r),
      MvPowerSeries.subst (padicVariableSubstitution p q)
          (freeProPMetabelianPowerSeriesVector p sourceData hbasis g i) *
        freeProPMetabelianPowerSeriesVector p sourceData hbasis
          (η (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j) =
      freeProPMetabelianPowerSeriesVector p sourceData hbasis (η g) j := by
  have h := freeProPMetabelianPowerSeries_chainRule p sourceData hbasis η g j
  simp only [freeProPMetabelianPowerSeriesCoefficientMap_eq_subst
    p sourceData hbasis η q hη] at h
  exact h

end CrowellExactSequence
