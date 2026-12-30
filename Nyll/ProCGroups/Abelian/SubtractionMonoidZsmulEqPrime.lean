/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Factorization.Induction

/-! # Divisibility by integers from divisibility by primes -/

@[expose] public section

/-- Surjectivity of multiplication by each prime implies surjectivity of multiplication
by any nonzero integer. -/
theorem SubtractionMonoid.exists_zsmul_eq_of_forall_prime {A : Type*} [SubtractionMonoid A]
    (h : ∀ p : ℕ, p.Prime → ∀ x : A, ∃ y : A, (p : ℤ) • y = x) :
    ∀ n : ℤ, n ≠ 0 → ∀ x : A, ∃ y : A, n • y = x := by
  have hnat (m : ℕ) : m ≠ 0 → Function.Surjective (fun y : A ↦ (m : ℤ) • y) :=
    Nat.recOnMul (fun hm ↦ (hm rfl).elim)
      (fun _ ↦ Function.RightInverse.surjective (g := id) fun x ↦ one_zsmul x)
      (fun p hp _ ↦ h p hp)
      (fun a b ha hb hab ↦ by
        simp only [Nat.cast_mul, mul_zsmul]
        exact (ha (left_ne_zero_of_mul hab)).comp (hb (right_ne_zero_of_mul hab)))
      m
  intro n hn
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hnat m (fun hm ↦ hn (by rw [hm, Nat.cast_zero]))
  · have hm : m ≠ 0 := fun hm ↦ hn (by rw [hm, Nat.cast_zero, neg_zero])
    intro x
    obtain ⟨y, hy⟩ := hnat m hm (-x)
    change (m : ℤ) • y = -x at hy
    exact ⟨y, by rw [neg_zsmul, hy, neg_neg]⟩
