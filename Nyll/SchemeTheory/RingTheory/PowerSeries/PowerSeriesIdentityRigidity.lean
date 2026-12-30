/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.PowerSeriesMatrixRigidity

/-!
# A commuting IA matrix is the identity

Subtracting the identity matrix converts the actual Jacobian commutation relation into the
positive-degree matrix relation. The full nonlinear multiplier is retained throughout.
-/

@[expose] public section

namespace MvPowerSeries

open scoped BigOperators

variable {σ ι R : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

/-- A semilinearly commuting matrix with identity constant term is itself the identity. -/
theorem matrix_eq_identity_of_semilinear_commutation
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (q : Rˣ) (hq : ¬ IsOfFinOrder q)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = (q : R) • X i)
    (M : ι → ι → MvPowerSeries σ R)
    (hM : ∀ i j, constantCoeff (M i j) = if i = j then (q : R) else 0)
    (J : ι → ι → MvPowerSeries σ R)
    (hJ : ∀ i j, constantCoeff (J i j) = if i = j then 1 else 0)
    (hcomm : ∀ i j, ∑ k, subst a (J i k) * M k j = ∑ k, M i k * J k j) :
    ∀ i j, J i j = if i = j then 1 else 0 := by
  let N : ι → ι → MvPowerSeries σ R :=
    fun i j => J i j - C (if i = j then (1 : R) else 0)
  have hN₀ (i j : ι) : constantCoeff (N i j) = 0 := by
    change constantCoeff (J i j - C (if i = j then (1 : R) else 0)) = 0
    rw [map_sub, constantCoeff_C, hJ, sub_self]
  have hleft (i j : ι) :
      (∑ k, C (if i = k then (1 : R) else 0) * M k j) = M i j := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, map_one, one_mul]
    · intro k _ hki
      rw [ite_eq_right (Ne.symm hki), map_zero, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hright (i j : ι) :
      (∑ k, M i k * C (if k = j then (1 : R) else 0)) = M i j := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, map_one, mul_one]
    · intro k _ hkj
      rw [ite_eq_right hkj, map_zero, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hNcomm (i j : ι) :
      ∑ k, subst a (N i k) * M k j = ∑ k, M i k * N k j := by
    simp only [N, subst_sub ha, subst_C, sub_mul, mul_sub, Finset.sum_sub_distrib,
      hleft, hright]
    exact congrArg (fun f : MvPowerSeries σ R => f - M i j) (hcomm i j)
  have hN := matrix_eq_zero_of_semilinear_commutation a ha ha₀ q hq ha₁ M hM N hN₀ hNcomm
  intro i j
  have h := congrFun (congrFun hN i) j
  change J i j - C (if i = j then (1 : R) else 0) = 0 at h
  have he := sub_eq_zero.mp h
  by_cases hij : i = j
  · simpa only [ite_eq_left hij, map_one] using he
  · simpa only [ite_eq_right hij, map_zero] using he

end MvPowerSeries
