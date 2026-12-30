/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.NonlinearPowerSeries

/-!
# Matrix rigidity for a nonlinear scalar substitution

The commuting-automorphism equation is a matrix relation `subst(N) * M = M * N`, with
constant matrices `N(0)=0` and `M(0)=q I`. The higher-degree terms of `M` occur on both
sides and are retained here. Coefficient induction proves `N=0` when the scalar q has
infinite order.
-/

@[expose] public section

namespace MvPowerSeries

open scoped BigOperators

variable {σ ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- At the first possible degree of a matrix, left multiplication only uses the
constant matrix of the multiplier. -/
theorem coeff_matrix_mul_of_le_order (q : R)
    (M : ι → ι → MvPowerSeries σ R)
    (hM : ∀ i j, constantCoeff (M i j) = if i = j then q else 0)
    (N : ι → ι → MvPowerSeries σ R) (d : σ →₀ ℕ)
    (hN : ∀ i j, d.degree ≤ (N i j).order) (i j : ι) :
    coeff d (∑ k, M i k * N k j) = q * coeff d (N i j) := by
  rw [map_sum]
  have hterm (k : ι) : coeff d (M i k * N k j) =
      (if i = k then q else 0) * coeff d (N k j) := by
    calc
      coeff d (M i k * N k j) = coeff d (N k j * M i k) :=
        congrArg (coeff d) (mul_comm _ _)
      _ = coeff d (N k j) * constantCoeff (M i k) :=
        coeff_mul_of_degree_le_order _ _ d (hN k j)
      _ = (if i = k then q else 0) * coeff d (N k j) := by rw [hM, mul_comm]
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro k _ hki
    rw [ite_eq_right (Ne.symm hki), zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- A positive-degree matrix commuting semilinearly with an infinite-order scalar
linear part is zero. This keeps the full nonlinear matrix on both sides. -/
theorem matrix_eq_zero_of_semilinear_commutation [IsDomain R]
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (q : Rˣ) (hq : ¬ IsOfFinOrder q)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = (q : R) • X i)
    (M : ι → ι → MvPowerSeries σ R)
    (hM : ∀ i j, constantCoeff (M i j) = if i = j then (q : R) else 0)
    (N : ι → ι → MvPowerSeries σ R)
    (hN₀ : ∀ i j, constantCoeff (N i j) = 0)
    (hcomm : ∀ i j, ∑ k, subst a (N i k) * M k j = ∑ k, M i k * N k j) :
    N = 0 := by
  have hcoeff : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n →
      ∀ i j, coeff d (N i j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd i j
      by_cases hn : n = 0
      · have hd₀ : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (hd.trans hn)
        rw [hd₀, coeff_zero_eq_constantCoeff_apply, hN₀]
      · have horder (k l : ι) : d.degree ≤ (N k l).order := by
          apply nat_le_order
          intro e he
          exact ih e.degree (he.trans_eq hd) e rfl k l
        have hc := congrArg (coeff d) (hcomm i j)
        rw [coeff_semilinear_matrix_action_of_le_order a ha ha₀ (q : R) ha₁
          M hM (N i) d (fun k => horder i k) j,
          coeff_matrix_mul_of_le_order (q : R) M hM N d horder i j] at hc
        have hqpow : (q : R) ^ d.degree ≠ 1 := by
          intro heq
          apply hq
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d.degree, ?_, Units.ext heq⟩
          rw [hd]
          exact Nat.pos_of_ne_zero hn
        have hz : (q : R) * ((q : R) ^ d.degree - 1) * coeff d (N i j) = 0 := by
          calc
            _ = (q : R) ^ (d.degree + 1) * coeff d (N i j) -
                (q : R) * coeff d (N i j) := by rw [pow_succ]; ring
            _ = 0 := sub_eq_zero.mpr hc
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero q.ne_zero (sub_ne_zero.mpr hqpow))
  funext i j
  apply MvPowerSeries.ext
  intro d
  exact hcoeff d.degree d rfl i j

end MvPowerSeries
