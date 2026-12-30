/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicComplement

/-!
# Ordinary integers within the digit model

Ribes–Zalesskii, Exercise 2.1.8(3). Natural numbers have eventually zero
digits. For negative integers the tail consists of the digit p−1.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The digits of a natural number are its usual base-p digits. -/
theorem digit_natCast (m n : ℕ) :
    (digit (m : ℤ_[p]) n).val = m / p ^ n % p := by
  change (PadicInt.toZModPow (n + 1) (m : ℤ_[p])).val / p ^ n = _
  rw [map_natCast, ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self]

/-- The digits of every natural number vanish eventually. -/
theorem digit_natCast_eventually_zero (m : ℕ) :
    ∃ N, ∀ n ≥ N, (digit (m : ℤ_[p]) n).val = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt m hp.one_lt
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [digit_natCast, Nat.div_eq_of_lt (hN.trans_le (Nat.pow_le_pow_right hp.pos hn)),
    Nat.zero_mod]

/-- With no nonzero digits beyond N−1 the expansion equals its prefix. -/
theorem eq_partialValue (x : ℤ_[p]) (N : ℕ) (h : ∀ n ≥ N, (digit x n).val = 0) :
    x = (partialValue p (coefficients (digit x)) N : ℤ_[p]) := by
  have hx := (hasSum_digit x).tsum_eq
  rw [tsum_eq_sum (s := range N)] at hx
  · rw [partialValue, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow, coefficients]
    exact hx.symm
  · intro i hi
    rw [h i (Nat.le_of_not_gt (fun hlt ↦ hi (mem_range.mpr hlt))),
      Nat.cast_zero, zero_mul]

/-- Exactly the nonnegative integers have eventually zero digits. -/
theorem is_natCast_iff (x : ℤ_[p]) :
    (∃ m : ℕ, x = (m : ℤ_[p])) ↔ ∃ N, ∀ n ≥ N, (digit x n).val = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    exact digit_natCast_eventually_zero m
  · rintro ⟨N, h⟩
    exact ⟨_, eq_partialValue x N h⟩

/-- Exactly the negative integers have tail digit p−1. -/
theorem is_negSucc_iff (x : ℤ_[p]) :
    (∃ m : ℕ, x = ((Int.negSucc m : ℤ) : ℤ_[p])) ↔
      ∃ N, ∀ n ≥ N, (digit x n).val = p - 1 := by
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨N, h⟩ := digit_natCast_eventually_zero (p := p) m
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [digit_negSucc, h n hn, Nat.sub_zero]
  · rintro ⟨N, h⟩
    have hx : ∃ m : ℕ, -(x + 1) = (m : ℤ_[p]) := by
      apply (is_natCast_iff _).mpr
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [digit_neg_succ]
      change p - 1 - (digit x n).val = 0
      rw [h n hn, Nat.sub_self]
    obtain ⟨m, hm⟩ := hx
    refine ⟨m, ?_⟩
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, ← hm,
      neg_add, neg_neg, add_neg_cancel_right]

/-- Characterization of the embedded copy of the ordinary integers. -/
theorem is_intCast_iff (x : ℤ_[p]) :
    (∃ m : ℤ, x = (m : ℤ_[p])) ↔
      (∃ N, ∀ n ≥ N, (digit x n).val = 0) ∨
      (∃ N, ∀ n ≥ N, (digit x n).val = p - 1) := by
  rw [← is_natCast_iff, ← is_negSucc_iff]
  constructor
  · rintro ⟨m | m, rfl⟩
    · exact Or.inl ⟨m, Int.cast_natCast m⟩
    · exact Or.inr ⟨m, rfl⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨m, (Int.cast_natCast m).symm⟩
    · exact ⟨Int.negSucc m, rfl⟩

end ProCGroups.PadicExpansion
