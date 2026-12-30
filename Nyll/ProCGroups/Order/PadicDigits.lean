/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicSeries
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Unique p-adic digit expansions

Ribes–Zalesskii, Exercise 2.1.8(3). Reading a digit only requires one
finite residue. The digit bijection is also a homeomorphism for the
product of discrete digit spaces.
-/

@[expose] public section

namespace ProCGroups.PadicExpansion

variable {p : ℕ}

/-- Regard a digit sequence as an ordinary sequence of natural numbers. -/
def coefficients (a : ℕ → Fin p) (i : ℕ) : ℕ := (a i).val

/-- The initial n digits form a canonical representative modulo p^n. -/
theorem partialValue_lt (a : ℕ → Fin p) (n : ℕ) :
    partialValue p (coefficients a) n < p ^ n := by
  induction n with
  | zero => simp only [partialValue, Finset.range_zero, Finset.sum_empty, pow_zero, zero_lt_one]
  | succ n ih =>
    rw [partialValue_succ, pow_succ']
    calc
      _ < p ^ n + (a n).val * p ^ n := Nat.add_lt_add_right ih _
      _ = ((a n).val + 1) * p ^ n := by rw [add_mul, one_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (a n).isLt

variable [Fact p.Prime]

/-- The leading digit of a residue modulo p^(n+1), allowing leading zeros. -/
def leadingDigit (n : ℕ) (x : ZMod (p ^ (n + 1))) : Fin p :=
  ⟨x.val / p ^ n, (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos n)).mpr
    (by rw [← pow_succ']; exact ZMod.val_lt _)⟩

/-- The digit at position n of a p-adic integer. -/
noncomputable def digit (x : ℤ_[p]) (n : ℕ) : Fin p :=
  leadingDigit n (PadicInt.toZModPow (n + 1) x)

/-- Reading all digits is continuous in the product topology. -/
theorem continuous_digit : Continuous (digit (p := p)) := by
  refine continuous_pi fun n ↦ ?_
  exact (continuous_of_discreteTopology (f := leadingDigit n)).comp
    (PadicInt.continuous_toZModPow (n + 1))

private theorem residue_mod (x : ℤ_[p]) (n : ℕ) :
    (PadicInt.toZModPow (n + 1) x).val % p ^ n = (PadicInt.toZModPow n x).val := by
  have h := pow_dvd_pow p (Nat.le_succ n)
  rw [← ZMod.val_natCast, ← map_natCast (ZMod.castHom h (ZMod (p ^ n))),
    ZMod.natCast_zmod_val, ResidueSequences.padic_transition]

/-- Truncating the digits gives the least residue. -/
theorem partialValue_digit (x : ℤ_[p]) (n : ℕ) :
    partialValue p (coefficients (digit x)) n = (PadicInt.toZModPow n x).val := by
  induction n with
  | zero =>
    have h := ZMod.val_lt (PadicInt.toZModPow 0 x)
    have hx : (PadicInt.toZModPow 0 x).val = 0 := Nat.lt_one_iff.mp h
    rw [hx, partialValue, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [partialValue_succ, ih, ← residue_mod]
    exact Nat.mod_add_div' _ _

/-- Expanding and evaluating recovers a p-adic integer. -/
theorem value_digit (x : ℤ_[p]) : value p (coefficients (digit x)) = x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [reduce_value, partialValue_digit, ZMod.natCast_zmod_val]

/-- Evaluating a sequence of digits and expanding gives the same sequence. -/
theorem digit_value (a : ℕ → Fin p) : digit (value p (coefficients a)) = a := by
  funext n
  apply Fin.ext
  change (PadicInt.toZModPow (n + 1) _).val / p ^ n = _
  rw [reduce_value, ZMod.val_natCast, Nat.mod_eq_of_lt (partialValue_lt a (n + 1)),
    partialValue_succ, Nat.add_mul_div_right _ _ (pow_pos (Fact.out : p.Prime).pos n),
    Nat.div_eq_of_lt (partialValue_lt a n), zero_add]
  rfl

/-- The p-adic integers, as a space, are a countable product of digit spaces. -/
noncomputable def digitHomeomorph (p : ℕ) [Fact p.Prime] : ℤ_[p] ≃ₜ (ℕ → Fin p) :=
  Continuous.homeoOfEquivCompactToT2
    (f := ⟨digit, fun a ↦ value p (coefficients a), value_digit, digit_value⟩)
    continuous_digit

/-- The canonical power series of a p-adic integer converges to that integer. -/
theorem hasSum_digit (x : ℤ_[p]) :
    HasSum (fun i ↦ ((digit x i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i) x := by
  have h := hasSum_value p (coefficients (digit x))
  rw [value_digit] at h
  exact h

/-- Uniqueness of the expansion, expressed directly in terms of convergence. -/
theorem hasSum_iff (a : ℕ → Fin p) (x : ℤ_[p]) :
    HasSum (fun i ↦ ((a i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i) x ↔ a = digit x := by
  constructor
  · intro h
    rw [h.unique (hasSum_value p (coefficients a)), digit_value]
  · rintro rfl
    exact hasSum_digit x

end ProCGroups.PadicExpansion
