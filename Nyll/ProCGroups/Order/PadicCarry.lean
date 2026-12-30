/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicDigits

/-!
# Addition and multiplication of expansions

For Exercise 2.1.8(3) of Ribes–Zalesskii. Both operations use the same
recursion to propagate the carries. The input is the termwise sum for
addition and the convolution for multiplication.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

open Finset

variable (p : ℕ)

/-- The carry into the nth place from all lower coefficients. -/
def carry (a : ℕ → ℕ) (n : ℕ) : ℕ := partialValue p a n / p ^ n

/-- There is no initial carry. -/
theorem carry_zero (a : ℕ → ℕ) : carry p a 0 = 0 := by
  rw [carry, partialValue, range_zero, sum_empty, Nat.zero_div]

/-- The raw coefficients of the product before propagating carries. -/
def convolution (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), a k * b (n - k)

variable [Fact p.Prime]

/-- The quotient after division by p is carried to the next place. -/
theorem carry_succ (a : ℕ → ℕ) (n : ℕ) :
    carry p a (n + 1) = (carry p a n + a n) / p := by
  rw [carry, partialValue_succ, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (pow_pos (Fact.out : p.Prime).pos n)]
  rfl

/-- The remainder after division by p is the output digit. -/
theorem digit_value_eq_carry (a : ℕ → ℕ) (n : ℕ) :
    (digit (value p a) n).val = (carry p a n + a n) % p := by
  change (PadicInt.toZModPow (n + 1) _).val / p ^ n = _
  rw [reduce_value, ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self,
    partialValue_succ, Nat.add_mul_div_right _ _ (pow_pos (Fact.out : p.Prime).pos n)]
  rfl

/-- Addition of the p-adic sums is termwise addition of coefficients. -/
theorem value_add (a b : ℕ → ℕ) :
    value p (a + b) = value p a + value p b := by
  unfold value
  rw [← (summable_norm p a).of_norm.tsum_add (summable_norm p b).of_norm]
  simp only [Pi.add_apply, Nat.cast_add, add_mul]

/-- Multiplication is given by the Cauchy product of the power series. -/
theorem value_convolution (a b : ℕ → ℕ) :
    value p (convolution a b) = value p a * value p b := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm p a)
    (summable_norm p b)]
  apply tsum_congr
  intro n
  rw [convolution, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.cast_mul, mul_mul_mul_comm (a k : ℤ_[p]) ((p : ℤ_[p]) ^ k),
    ← pow_add, Nat.add_sub_of_le hkn]

variable {p}

/-- Digitwise addition with carries. -/
theorem digit_add (x y : ℤ_[p]) (n : ℕ) :
    (digit (x + y) n).val =
      (carry p (coefficients (digit x) + coefficients (digit y)) n +
        ((digit x n).val + (digit y n).val)) % p := by
  have h := digit_value_eq_carry p (coefficients (digit x) + coefficients (digit y)) n
  rw [value_add, value_digit, value_digit] at h
  exact h

/-- Digitwise multiplication with carries. -/
theorem digit_mul (x y : ℤ_[p]) (n : ℕ) :
    (digit (x * y) n).val =
      (carry p (convolution (coefficients (digit x)) (coefficients (digit y))) n +
        ∑ k ∈ range (n + 1), (digit x k).val * (digit y (n - k)).val) % p := by
  have h := digit_value_eq_carry p
    (convolution (coefficients (digit x)) (coefficients (digit y))) n
  rw [value_convolution, value_digit, value_digit] at h
  exact h

end ProCGroups.PadicExpansion
