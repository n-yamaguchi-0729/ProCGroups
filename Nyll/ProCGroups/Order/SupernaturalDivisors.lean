/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.Supernatural

/-!
# Divisors of a supernatural number

Positive integer divisors form a directed system whose lcm is the original
number. These facts construct closed subgroups of prescribed index by
intersecting open subgroups.
-/

@[expose] public section

namespace ProCGroups.Supernatural

/-- Prime exponents of an ordinary lcm are pointwise maxima. -/
theorem ofNat_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ofNat (a.lcm b) = ofNat a ⊔ ofNat b := by
  funext p
  rw [ofNat_apply (Nat.lcm_ne_zero ha hb), Pi.sup_apply, ofNat_apply ha, ofNat_apply hb,
    Nat.factorization_lcm ha hb, Finsupp.sup_apply]
  exact (show Monotone (Nat.cast : ℕ → ℕ∞) from
    fun _ _ h ↦ ENat.natCast_le_natCast.mpr h).map_sup _ _

/-- The positive integers dividing a supernatural number. -/
abbrev FiniteDivisor (n : Supernatural) := {m : ℕ // m ≠ 0 ∧ ofNat m ≤ n}

instance (n : Supernatural) : Nonempty (FiniteDivisor n) :=
  ⟨⟨1, one_ne_zero, ofNat_one.le.trans (fun _ ↦ zero_le)⟩⟩

/-- Every pair of finite divisors divides a common finite divisor. -/
theorem directed_finiteDivisors (n : Supernatural) :
    Directed (· ∣ ·) (fun m : FiniteDivisor n ↦ m.val) := by
  intro a b
  refine ⟨⟨a.val.lcm b.val, Nat.lcm_ne_zero a.property.1 b.property.1, ?_⟩,
    Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  rw [ofNat_lcm a.property.1 b.property.1]
  exact sup_le a.property.2 b.property.2

/-- A supernatural number is the lcm of its finite divisors. -/
theorem iSup_ofNat_finiteDivisors (n : Supernatural) :
    (⨆ m : FiniteDivisor n, ofNat m.val) = n := by
  refine le_antisymm (iSup_le fun m ↦ m.property.2) (fun p ↦ ?_)
  rw [iSup_apply]
  have h (e : ℕ) (he : (e : ℕ∞) ≤ n p) :
      (e : ℕ∞) ≤ ⨆ m : FiniteDivisor n, ofNat m.val p := by
    have hd : ofNat (p.val ^ e) ≤ n := by
      rw [ofNat_prime_pow, primePower_le_iff]
      exact he
    refine le_iSup_of_le
      (⟨p.val ^ e, pow_ne_zero _ p.property.ne_zero, hd⟩ : FiniteDivisor n) ?_
    change (e : ℕ∞) ≤ ofNat (p.val ^ e) p
    rw [ofNat_prime_pow, primePower_self]
  cases he : n p using ENat.recTopCoe with
  | top =>
    rw [← ENat.iSup_natCast]
    exact iSup_le fun e ↦ h e (le_top.trans he.ge)
  | coe e => exact h e he.ge

/-- A divisor of a power of one prime is a power of that prime. -/
theorem eq_primePower_of_le {p : Nat.Primes} {m : Supernatural} {e : ℕ∞}
    (h : m ≤ primePower p e) : m = primePower p (m p) := by
  funext q
  by_cases hq : q = p
  · rw [hq, primePower_self]
  · rw [primePower_of_ne hq]
    exact le_antisymm ((h q).trans (primePower_of_ne hq e).le) zero_le

/-- The supernatural power with infinite exponent is the lcm of the
ordinary powers of the prime. -/
theorem iSup_ofNat_prime_pow (p : Nat.Primes) :
    (⨆ e : ℕ, ofNat (p.val ^ e)) = primePower p ⊤ := by
  refine le_antisymm (iSup_le fun e ↦ ?_) ?_
  · rw [ofNat_prime_pow, primePower_le_iff, primePower_self]
    exact le_top
  · rw [primePower_le_iff, iSup_apply, ← ENat.iSup_natCast]
    refine iSup_mono fun e ↦ ?_
    rw [ofNat_prime_pow, primePower_self]

end ProCGroups.Supernatural
