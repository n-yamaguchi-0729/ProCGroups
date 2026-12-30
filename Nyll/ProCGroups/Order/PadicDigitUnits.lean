/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicDigits

/-!
# Units and valuations from digits

The constant digit detects units in the p-adic integer ring
(Ribes–Zalesskii, Exercise 2.1.8(4)). More generally the first
nonzero digit of a nonzero integer gives its p-adic valuation.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Divisibility by p^n means the first n digits vanish. -/
theorem pow_dvd_iff (x : ℤ_[p]) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ ∀ i < n, (digit x i).val = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    ← ZMod.val_eq_zero, ← partialValue_digit, partialValue,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  have hp := (Fact.out : p.Prime).ne_zero
  simp only [mem_range, coefficients, Nat.mul_eq_zero, pow_ne_zero _ hp, or_false]

/-- The valuation of a nonzero p-adic integer is the position of
its first nonzero digit. -/
theorem isLeast_valuation {x : ℤ_[p]} (hx : x ≠ 0) :
    IsLeast {n | (digit x n).val ≠ 0} x.valuation := by
  have h (n : ℕ) : n ≤ x.valuation ↔ ∀ i < n, (digit x i).val = 0 := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation x hx n, Ideal.mem_span_singleton, pow_dvd_iff]
  have h₀ := (h _).mp le_rfl
  constructor
  · intro hzero
    apply Nat.not_succ_le_self x.valuation
    refine (h _).mpr (fun i hi ↦ ?_)
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · exact hzero
    · exact h₀ i hlt
  · intro i hi
    exact Nat.le_of_not_gt fun hlt ↦ hi (h₀ i hlt)

/-- A p-adic integer is invertible precisely when its first digit is nonzero. -/
theorem isUnit_iff_digit_ne_zero (x : ℤ_[p]) :
    IsUnit x ↔ (digit x 0).val ≠ 0 := by
  rw [← not_iff_not, not_not, PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd,
    ← pow_one (p : ℤ_[p]), pow_dvd_iff]
  exact ⟨fun h ↦ h 0 zero_lt_one, fun h i hi ↦ Nat.lt_one_iff.mp hi ▸ h⟩

/-- A series of digits represents a unit if and only if the constant
coefficient does not vanish. -/
theorem isUnit_value_iff (a : ℕ → Fin p) :
    IsUnit (value p (coefficients a)) ↔ (a 0).val ≠ 0 := by
  rw [isUnit_iff_digit_ne_zero, digit_value]

end ProCGroups.PadicExpansion
