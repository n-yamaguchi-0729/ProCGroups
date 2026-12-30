/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PadicAbelianization
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# P-adic group-like monomials in power series

Binomial coefficients give a continuous multiplicative representation of the actual free
pro-p abelianization in power series, with basis images `1 + X i`. This is constructed
before using any completed-group-algebra comparison.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open MvPowerSeries.WithPiTopology

universe u

/-- Renaming variables is continuous for the coefficientwise topologies. -/
theorem continuous_powerSeriesRename
    {I J R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R]
    (f : I → J) [Filter.TendstoCofinite f] :
    Continuous (MvPowerSeries.rename (R := R) f) := by
  apply continuous_pi
  intro d
  change Continuous (fun a : MvPowerSeries I R =>
    MvPowerSeries.coeff d (MvPowerSeries.rename f a))
  simp only [MvPowerSeries.coeff_rename]
  exact continuous_finsetSum _ (fun e _ => MvPowerSeries.WithPiTopology.continuous_coeff R e)

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The binomial series depends continuously on its p-adic exponent. -/
theorem continuous_padicBinomialSeries :
    Continuous (PowerSeries.binomialSeries ℤ_[p] : ℤ_[p] → PowerSeries ℤ_[p]) := by
  apply continuous_pi
  intro d
  change Continuous (fun a : ℤ_[p] => Ring.choose a (d ()) * 1)
  exact (PadicInt.continuous_choose (d ())).mul continuous_const

/-- Binomial series form a continuous multiplicative representation of p-adic addition. -/
def padicBinomialHom : Multiplicative ℤ_[p] →ₜ* PowerSeries ℤ_[p] where
  toFun a := PowerSeries.binomialSeries ℤ_[p] a.toAdd
  map_one' := PowerSeries.binomialSeries_zero
  map_mul' a b := PowerSeries.binomialSeries_add a.toAdd b.toAdd
  continuous_toFun := (continuous_padicBinomialSeries p).comp continuous_toAdd

variable {I : Type u}

/-- The p-adic power of one designated formal unit `1 + X i`. -/
def padicVariablePower (i : I) : Multiplicative ℤ_[p] →ₜ* MvPowerSeries I ℤ_[p] where
  toMonoidHom := (MvPowerSeries.rename (R := ℤ_[p]) (fun _ : Unit => i)).toMonoidHom.comp
    (padicBinomialHom p).toMonoidHom
  continuous_toFun := (continuous_powerSeriesRename (R := ℤ_[p]) (fun _ : Unit => i)).comp
    (padicBinomialHom p).continuous

/-- The exponent one gives the designated formal unit. -/
theorem padicVariablePower_one (i : I) :
    padicVariablePower p i (Multiplicative.ofAdd (1 : ℤ_[p])) = 1 + MvPowerSeries.X i := by
  change MvPowerSeries.rename (fun _ : Unit => i) (PowerSeries.binomialSeries ℤ_[p] (1 : ℤ_[p])) = _
  have h : PowerSeries.binomialSeries ℤ_[p] (1 : ℤ_[p]) = 1 + PowerSeries.X := by
    simpa only [Nat.cast_one, pow_one] using
      (PowerSeries.binomialSeries_nat (A := ℤ_[p]) (R := ℤ_[p]) 1)
  rw [h, map_add, map_one]
  exact congrArg (fun a : MvPowerSeries I ℤ_[p] => 1 + a)
    (MvPowerSeries.rename_X (R := ℤ_[p]) (fun _ : Unit => i) ())

variable [Fintype I]

/-- The product of the designated formal units to all p-adic coordinate powers. -/
def padicMonomial : (I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* MvPowerSeries I ℤ_[p] where
  toFun a := ∏ i, padicVariablePower p i (a i).down
  map_one' := by
    simp only [Pi.one_apply, ULift.one_down, map_one, Finset.prod_const_one]
  map_mul' a b := by
    simp only [Pi.mul_apply, ULift.mul_down, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ (fun i _ =>
    (padicVariablePower p i).continuous.comp (continuous_uliftDown.comp (continuous_apply i)))

/-- A standard p-adic vector maps to the corresponding formal unit. -/
theorem padicMonomial_basis (i : I) :
    padicMonomial p (padicBasisVector p i) = 1 + MvPowerSeries.X i := by
  classical
  change (∏ j, padicVariablePower p j ((Pi.mulSingle i
    (ULift.up (Multiplicative.ofAdd (1 : ℤ_[p]))) :
      I → ULift.{u} (Multiplicative ℤ_[p])) j).down) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
    exact padicVariablePower_one p i
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, ULift.one_down, map_one]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable [Fintype sourceData.basis]

/-- The actual free pro-p abelianization acts by formal p-adic monomials. -/
def freeProPAbelianMonomial :
    TopologicalAbelianization sourceData.carrier →ₜ* MvPowerSeries sourceData.basis ℤ_[p] :=
  (padicMonomial p).comp (freeProPAbelianCoordinates p sourceData)

/-- The actual abelianized free basis has the required formal-unit images. -/
theorem freeProPAbelianMonomial_basis (i : sourceData.basis) :
    freeProPAbelianMonomial p sourceData
      (Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i)) =
        1 + MvPowerSeries.X i := by
  change padicMonomial p (freeProPAbelianCoordinates p sourceData
    (Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i))) = _
  rw [freeProPAbelianCoordinates_basis, padicMonomial_basis]

end ProCGroups.FreeProC
