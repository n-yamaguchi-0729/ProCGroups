/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.PadicSeriesRigidity

/-!
# First-order formulas for the IA normalization

The actual nonlinear substitution and a scalar constant Jacobian determine the first-order
terms of both matrix actions. A conjugation changes the selected coefficient by the product
of the original scalar exponent and the original constant coordinate.
-/

@[expose] public section

namespace MvPowerSeries

open scoped BigOperators

variable {σ ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- First-order multiplication of scalar-constant and identity-constant matrices. -/
theorem coeff_single_matrix_mul_of_scalar_constants (q : R)
    (M J : ι → ι → MvPowerSeries σ R)
    (hM : ∀ i j, constantCoeff (M i j) = if i = j then q else 0)
    (hJ : ∀ i j, constantCoeff (J i j) = if i = j then 1 else 0)
    (i j : ι) (l : σ) :
    coeff (Finsupp.single l 1) (∑ k, M i k * J k j) =
      coeff (Finsupp.single l 1) (M i j) + q * coeff (Finsupp.single l 1) (J i j) := by
  simp only [map_sum, coeff_single_mul, hM, hJ, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A scalar conjugator contributes exactly its linear term times the original constant vector. -/
theorem coeff_single_conjugation_of_transverse_scalar
    (S T v w : MvPowerSeries σ R) (l : σ)
    (hS : constantCoeff S = 1) (hT : constantCoeff T = 1)
    (hTl : coeff (Finsupp.single l 1) T = 0) :
    coeff (Finsupp.single l 1) (S * v + (1 - T) * w) =
      coeff (Finsupp.single l 1) v + constantCoeff v * coeff (Finsupp.single l 1) S := by
  classical
  have h1 : coeff (Finsupp.single l 1) (1 : MvPowerSeries σ R) = 0 := by
    rw [coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)]
  simp only [map_add, coeff_single_mul, hS, map_sub, map_one, hT, sub_self,
    one_mul, zero_mul, h1, hTl, mul_zero, add_zero]

end MvPowerSeries

namespace ProCGroups.FreeProC

open MvPowerSeries
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime] {σ ι : Type*} [Finite σ] [Fintype ι] [DecidableEq ι]

/-- First-order terms of the actual semilinear Fox matrix action have weights one and q squared. -/
theorem coeff_single_padic_semilinear_matrix_action (q : ℤ_[p])
    (M J : ι → ι → MvPowerSeries σ ℤ_[p])
    (hM : ∀ i j, constantCoeff (M i j) = if i = j then q else 0)
    (hJ : ∀ i j, constantCoeff (J i j) = if i = j then 1 else 0)
    (i j : ι) (l : σ) :
    coeff (Finsupp.single l 1)
        (∑ k, subst (padicVariableSubstitution p q) (J i k) * M k j) =
      coeff (Finsupp.single l 1) (M i j) + q ^ 2 * coeff (Finsupp.single l 1) (J i j) := by
  simp only [map_sum, coeff_single_mul, constantCoeff_padicVariableSubstitution,
    coeff_single_padicVariableSubstitution, hJ, hM, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end ProCGroups.FreeProC
