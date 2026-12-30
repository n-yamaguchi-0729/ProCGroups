/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Prime.Basic

/-! # Prime torsion suffices to test torsion-freeness -/

@[expose] public section

namespace ProCGroups

/-- If every prime-power equation of exponent a prime is trivial, the group
has no nontrivial element of finite order. -/
theorem isMulTorsionFree_of_prime_torsion_trivial
    {G : Type*} [Group G]
    (h : ∀ p : ℕ, p.Prime → ∀ g : G, g ^ p = 1 → g = 1) : IsMulTorsionFree G := by
  have hall : ∀ n : ℕ, ∀ g : G, 0 < n → g ^ n = 1 → g = 1 := by
    apply induction_on_primes
    · intro g hn
      exact False.elim (Nat.not_lt_zero 0 hn)
    · intro g _ hg
      simpa only [pow_one] using hg
    · intro p a hp ih g hpa hg
      have ha : 0 < a := Nat.pos_of_ne_zero (by
        intro hz
        simp only [hz, mul_zero, lt_self_iff_false] at hpa)
      apply ih g ha
      apply h p hp (g ^ a)
      rw [← pow_mul, Nat.mul_comm a p]
      exact hg
  apply (isMulTorsionFree_iff_not_isOfFinOrder (G := G)).mpr
  intro g hne hfin
  exact hne (hall (orderOf g) g hfin.orderOf_pos (pow_orderOf_eq_one g))

end ProCGroups
