/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicNonlinearSubstitution
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Linear terms determine actual p-adic monomials

The coefficient of X_i in the actual product of p-adic formal units is its original
exponent. Multiplication by the monomial with the opposite linear coefficients removes every
linear term of a series with constant term one. These are the two normalization steps in the
conjugacy argument.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

open scoped BigOperators

variable {σ R : Type*} [CommRing R]

/-- Evaluating a formal partial derivative at zero gives the original linear coefficient. -/
theorem constantCoeff_pderiv_eq_coeff_single (f : MvPowerSeries σ R) (j : σ) :
    constantCoeff (pderiv j f) = coeff (Finsupp.single j 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp only [zero_add, zero_apply, Nat.cast_zero, mul_one]

/-- The linear coefficient of a product only uses the two constant and linear coefficients. -/
theorem coeff_single_mul (f g : MvPowerSeries σ R) (j : σ) :
    coeff (Finsupp.single j 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single j 1) g +
        constantCoeff g * coeff (Finsupp.single j 1) f := by
  rw [← constantCoeff_pderiv_eq_coeff_single, (pderiv j).leibniz]
  change constantCoeff (f * pderiv j g + g * pderiv j f) = _
  rw [map_add, map_mul, map_mul, constantCoeff_pderiv_eq_coeff_single,
    constantCoeff_pderiv_eq_coeff_single]

/-- Linear coefficients add under a finite product of series with constant term one. -/
theorem coeff_single_prod_of_constantCoeff_one {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ R) (hf : ∀ i, constantCoeff (f i) = 1) (j : σ) :
    coeff (Finsupp.single j 1) (∏ i ∈ s, f i) =
      ∑ i ∈ s, coeff (Finsupp.single j 1) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, coeff_one,
        ite_eq_right (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)]
  | @insert i s hi ih =>
      have hc : constantCoeff (∏ k ∈ s, f k) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one (fun k _ => hf k)
      rw [Finset.prod_insert hi, Finset.sum_insert hi, coeff_single_mul, hf, hc,
        one_mul, one_mul, ih, add_comm]

end MvPowerSeries

namespace ProCGroups.FreeProC

open MvPowerSeries
open scoped BigOperators

universe u

variable (p : ℕ) [Fact (Nat.Prime p)] {I : Type u}

/-- The original exponent is the linear coefficient at the chosen variable. -/
theorem coeff_single_padicVariablePower [DecidableEq I] (i j : I) (q : ℤ_[p]) :
    coeff (Finsupp.single j 1) (padicVariablePower p i (Multiplicative.ofAdd q)) =
      if j = i then q else 0 := by
  have h := congrArg (coeff (Finsupp.single j 1)) (padicVariablePower_linearPart p i q)
  simp only [coeff_homogeneousComponent, Finsupp.degree_single, ite_true,
    coeff_smul, coeff_index_single_X] at h
  by_cases hji : j = i
  · simpa only [ite_eq_left hji, mul_one] using h
  · simpa only [ite_eq_right hji, mul_zero] using h

variable [Fintype I]

/-- The actual p-adic monomial has constant term one. -/
theorem padicMonomial_constantCoeff (a : I → ULift.{u} (Multiplicative ℤ_[p])) :
    constantCoeff (padicMonomial p a) = 1 := by
  change constantCoeff (∏ i, padicVariablePower p i (a i).down) = 1
  rw [map_prod]
  exact Finset.prod_eq_one (fun i _ => padicVariablePower_constantCoeff p i (a i).down.toAdd)

/-- Linear coefficients of an actual p-adic monomial are exactly its original coordinates. -/
theorem coeff_single_padicMonomial (a : I → ULift.{u} (Multiplicative ℤ_[p])) (j : I) :
    coeff (Finsupp.single j 1) (padicMonomial p a) = (a j).down.toAdd := by
  classical
  change coeff (Finsupp.single j 1)
    (∏ i, padicVariablePower p i (Multiplicative.ofAdd (a i).down.toAdd)) = _
  rw [coeff_single_prod_of_constantCoeff_one _ _
    (fun i => padicVariablePower_constantCoeff p i (a i).down.toAdd)]
  simp only [coeff_single_padicVariablePower]
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro i _ hij
    exact ite_eq_right (Ne.symm hij)
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- An actual p-adic monomial with every linear coefficient zero is the identity. -/
theorem padicMonomial_eq_one_of_linearCoefficients_zero
    (a : I → ULift.{u} (Multiplicative ℤ_[p]))
    (ha : ∀ j, coeff (Finsupp.single j 1) (padicMonomial p a) = 0) :
    padicMonomial p a = 1 := by
  have ha₁ : a = 1 := by
    funext j
    apply ULift.ext
    apply Multiplicative.toAdd.injective
    exact (coeff_single_padicMonomial p a j).symm.trans (ha j)
  rw [ha₁, map_one]

/-- The actual monomial which cancels the linear coefficients of the given series. -/
def cancelLinearMonomial (B : MvPowerSeries I ℤ_[p]) : MvPowerSeries I ℤ_[p] :=
  padicMonomial p (fun i => ULift.up
    (Multiplicative.ofAdd (-coeff (Finsupp.single i 1) B)))

/-- Normalization by actual p-adic powers preserves the constant term one. -/
theorem constantCoeff_mul_cancelLinearMonomial (B : MvPowerSeries I ℤ_[p])
    (hB : constantCoeff B = 1) : constantCoeff (B * cancelLinearMonomial p B) = 1 := by
  rw [map_mul, hB, cancelLinearMonomial, padicMonomial_constantCoeff, one_mul]

/-- Normalization by the negative original coefficients removes all linear terms. -/
theorem coeff_single_mul_cancelLinearMonomial (B : MvPowerSeries I ℤ_[p])
    (hB : constantCoeff B = 1) (j : I) :
    coeff (Finsupp.single j 1) (B * cancelLinearMonomial p B) = 0 := by
  rw [coeff_single_mul, hB, cancelLinearMonomial, padicMonomial_constantCoeff,
    coeff_single_padicMonomial, one_mul, one_mul]
  exact neg_add_cancel _

end ProCGroups.FreeProC
