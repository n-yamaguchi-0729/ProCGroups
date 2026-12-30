/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SubtractionMonoidZsmulEqPrime

/-! # Integer divisibility from divisibility by prime natural numbers -/

@[expose] public section

theorem SubtractionMonoid.exists_zsmul_eq_of_forall_prime_nsmul {A : Type*}
    [SubtractionMonoid A]
    (h : ∀ p : ℕ, p.Prime → ∀ x : A, ∃ y : A, p • y = x) :
    ∀ n : ℤ, n ≠ 0 → ∀ x : A, ∃ y : A, n • y = x :=
  SubtractionMonoid.exists_zsmul_eq_of_forall_prime fun p hp ↦ by
    simpa only [natCast_zsmul] using h p hp
