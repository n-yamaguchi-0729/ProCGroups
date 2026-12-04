/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxReduction
public import Nyll.ProCGroups.FreeProC.ProPChosenGenerators
public import Nyll.SchemeTheory.RingTheory.PowerSeries.PowerSeriesFirstOrderAction

/-!
# The actual first-order change under generator conjugation

Conjugation by x_i^b adds q b to the coefficient of X_i in the jth actual Fox coordinate
when the original abelian image is x_j^q and i differs from j. These are exactly the
normalization and commutator coefficients for IA rigidity.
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
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis
local notation "V" => freeProPMetabelianPowerSeriesVector p sourceData hbasis
local notation "s" => freeProPMetabelianFoxScalar p sourceData hbasis
local notation "A" => freeProPMetabelianAbelianProjection p sourceData hbasis
local notation "E" => freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis
local notation "x" => freeProPChosenMetabelianGenerator p sourceData hbasis

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- The actual scalar of a p-adic generator power is its original binomial series. -/
theorem freeProPMetabelianPowerSeriesScalar_padicGenerator
    (i : ULift.{u} (Fin r)) (b : ℤ_[p]) :
    (E).symm (s (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd b))) = padicVariablePower p i (Multiplicative.ofAdd b) := by
  change (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
    (A (padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd b)))) = _
  rw [map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (freeProPAbelian_hasOpenNormalBasis p sourceData) A]
  exact freeProPChosenPowerSeriesInverse_padicPower p sourceData hbasis i b

/-- Actual generator conjugation has the precise first-order coefficient used
for IA normalization. -/
theorem coeff_single_freeProPMetabelianPowerSeriesVector_conj_generator_power
    (i j : ULift.{u} (Fin r)) (hij : i ≠ j) (g : 𝓜) (q b : ℤ_[p])
    (hg : A g = padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData)
      (A (x j)) (Multiplicative.ofAdd q)) :
    let k := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd b)
    coeff (Finsupp.single i 1) (V (k * g * k⁻¹) j) =
      coeff (Finsupp.single i 1) (V g j) + q * b := by
  classical
  dsimp only
  let k := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
    (x i) (Multiplicative.ofAdd b)
  have hscalar : (E).symm (s g) = padicVariablePower p j (Multiplicative.ofAdd q) := by
    change (E).symm (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐 (A g)) = _
    rw [hg]
    exact freeProPChosenPowerSeriesInverse_padicPower p sourceData hbasis j q
  have hS : constantCoeff ((E).symm (s k)) = 1 := by
    rw [constantCoeff_chosenPowerSeriesInverse, proPCompletedAugmentation_metabelianScalar]
  have hT : constantCoeff ((E).symm (s g)) = 1 := by
    rw [constantCoeff_chosenPowerSeriesInverse, proPCompletedAugmentation_metabelianScalar]
  have hTl : coeff (Finsupp.single i 1) ((E).symm (s g)) = 0 := by
    rw [hscalar, coeff_single_padicVariablePower, ite_eq_right hij]
  have hSl : coeff (Finsupp.single i 1) ((E).symm (s k)) = b := by
    rw [freeProPMetabelianPowerSeriesScalar_padicGenerator,
      coeff_single_padicVariablePower, ite_eq_left rfl]
  have hv : constantCoeff (V g j) = q := by
    rw [freeProPMetabelianPowerSeriesVector, constantCoeff_chosenPowerSeriesInverse,
      proPCompletedAugmentation_FoxVector, hg, freeProPChosenAbelianCoordinates_padicPower,
      freeProPChosenMetabelianGenerator, freeProPChosenAbelianCoordinates_projection_generator,
      Pi.mulSingle_eq_same,
      toAdd_ofAdd, mul_one]
  have hconj := congrArg (fun v : ULift.{u} (Fin r) → Λ => (E).symm (v j))
    (freeProPMetabelianFoxVector_conj p sourceData hbasis k g)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one]
    at hconj
  calc
    coeff (Finsupp.single i 1) (V (k * g * k⁻¹) j) =
        coeff (Finsupp.single i 1)
          ((E).symm (s k) * V g j + (1 - (E).symm (s g)) * V k j) :=
      congrArg (coeff (Finsupp.single i 1)) hconj
    _ = coeff (Finsupp.single i 1) (V g j) + constantCoeff (V g j) *
        coeff (Finsupp.single i 1) ((E).symm (s k)) :=
      coeff_single_conjugation_of_transverse_scalar _ _ _ _ i hS hT hTl
    _ = coeff (Finsupp.single i 1) (V g j) + q * b := by rw [hv, hSl]

end CrowellExactSequence
