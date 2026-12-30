/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicDigits

/-!
# The digit complement

Complementing each digit gives the expansion of −x−1. In particular it
converts the expansions of natural numbers to the negative integers.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

variable {p : ℕ}

/-- Replace a digit a by p−1−a in every position. -/
def complement (a : ℕ → Fin p) (i : ℕ) : Fin p :=
  ⟨p - 1 - (a i).val,
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt (a i).isLt) one_pos)⟩

/-- A digit and its complement add to p−1. -/
theorem add_complement (a : ℕ → Fin p) (i : ℕ) :
    (a i).val + (complement a i).val = p - 1 :=
  Nat.add_sub_of_le (Nat.le_sub_one_of_lt (a i).isLt)

/-- Prefixes of a sequence and its complement add to p^n−1. -/
theorem partialValue_complement (a : ℕ → Fin p) (n : ℕ) :
    partialValue p (coefficients a) n + partialValue p (coefficients (complement a)) n + 1 =
      p ^ n := by
  induction n with
  | zero =>
    simp only [partialValue, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
  | succ n ih =>
    have hp := Nat.zero_lt_of_lt (a n).isLt
    rw [partialValue_succ, partialValue_succ, add_add_add_comm, add_right_comm,
      ih, ← add_mul, coefficients, coefficients, add_complement, pow_succ']
    calc
      _ = ((p - 1) + 1) * p ^ n := by rw [add_mul, one_mul, add_comm]
      _ = _ := by rw [Nat.sub_add_cancel hp]

variable [Fact p.Prime]

/-- Complementary expansions have sum −1. -/
theorem value_complement (a : ℕ → Fin p) :
    value p (coefficients (complement a)) = -(value p (coefficients a) + 1) := by
  rw [eq_neg_iff_add_eq_zero, ← add_assoc, add_comm _ (value p (coefficients a))]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_add, map_add, map_one, reduce_value, reduce_value, ← Nat.cast_add, map_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, partialValue_complement, ZMod.natCast_self]

/-- Negating a successor complements every digit. -/
theorem digit_neg_succ (x : ℤ_[p]) :
    digit (-(x + 1)) = complement (digit x) := by
  have h := value_complement (digit x)
  rw [value_digit] at h
  rw [← h, digit_value]

/-- In a negative integer −(m+1) the digits are the complements of the digits of m. -/
theorem digit_negSucc (m n : ℕ) :
    (digit ((Int.negSucc m : ℤ) : ℤ_[p]) n).val = p - 1 - (digit (m : ℤ_[p]) n).val := by
  rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, digit_neg_succ]
  rfl

end ProCGroups.PadicExpansion
