/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.GeneralLinearResidues
public import Mathlib.GroupTheory.Sylow

/-!
# Sylow indices in finite general linear groups

Extract the power of the residue characteristic and reverse the remaining
product. All positive precisions give the same prime-to-p index.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix Finset

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime] {m : ℕ}

/-- Splitting the order into a prime power and a prime-to-p part. -/
theorem card_prime_pow_factored (hm : m ≠ 0) :
    Nat.card (GL n (ZMod (p ^ m))) =
      p ^ ((m - 1) * Fintype.card n ^ 2 + (∑ i : Fin (Fintype.card n), i.val)) *
      ∏ i : Fin (Fintype.card n), (p ^ (i.val + 1) - 1) := by
  have he (k : ℕ) (i : Fin k) :
      p ^ k - p ^ i.val = p ^ i.val * (p ^ (i.rev.val + 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Fin.val_rev,
      show i.val + (k - (i.val + 1) + 1) = k by omega]
  rw [card_prime_pow n p hm, pow_add, mul_assoc]
  apply congrArg (p ^ ((m - 1) * Fintype.card n ^ 2) * ·)
  rw [prod_congr rfl (fun i _ ↦ he _ i), prod_mul_distrib, prod_pow_eq_pow_sum]
  apply congrArg (p ^ (∑ i : Fin (Fintype.card n), i.val) * ·)
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)

/-- This factor of the order has no prime divisor equal to p. -/
theorem coprime_sylow_index (k : ℕ) :
    p.Coprime (∏ i : Fin k, (p ^ (i.val + 1) - 1)) := by
  have hp : p.Prime := Fact.out
  apply Nat.Coprime.prod_right
  intro i _
  apply hp.coprime_iff_not_dvd.mpr
  rw [Nat.dvd_sub_iff_right (one_le_pow₀ hp.one_le) (dvd_pow_self _ (Nat.succ_ne_zero _))]
  exact hp.not_dvd_one

/-- The index of every p-Sylow subgroup is independent of the positive
exponent in the modulus. -/
theorem index_sylow (hm : m ≠ 0) (P : Sylow p (GL n (ZMod (p ^ m)))) :
    P.index = ∏ i : Fin (Fintype.card n), (p ^ (i.val + 1) - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, he⟩ := P.isPGroup.exists_card_eq
  apply Nat.dvd_antisymm
  · apply ((hp.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right
      ((m - 1) * Fintype.card n ^ 2 + (∑ i : Fin (Fintype.card n), i.val))).dvd_of_dvd_mul_left
    rw [← card_prime_pow_factored n p hm]
    exact P.index_dvd_card
  · apply ((coprime_sylow_index p (Fintype.card n)).symm.pow_right e).dvd_of_dvd_mul_left
    rw [← he, P.card_mul_index, card_prime_pow_factored n p hm]
    exact dvd_mul_left _ _

end ProCGroups.GeneralLinear
