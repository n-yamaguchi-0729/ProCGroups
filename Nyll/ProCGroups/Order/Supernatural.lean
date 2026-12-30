/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Supernatural numbers in prime exponent coordinates

As in Ribes–Zalesskii, §2.3, a supernatural number assigns an extended
natural exponent to each prime. Divisibility is `≤`, multiplication in
exponent coordinates is `+`, and the empty product has exponent vector
`0`. The complete lattice operations `iInf` and `iSup` give arbitrary gcds
and lcms.
-/

@[expose] public section

namespace ProCGroups

/-- A supernatural number in prime exponent coordinates. -/
abbrev Supernatural := Nat.Primes → ℕ∞

namespace Supernatural

noncomputable section

/-- Prime exponents of a natural number. Zero is sent to the universal
multiple so that divisibility is respected for every natural number. -/
def ofNat (m : ℕ) : Supernatural :=
  if m = 0 then ⊤ else fun p ↦ m.factorization p.val

/-- The universal multiple is divisible by every positive integer. -/
theorem ofNat_zero : ofNat 0 = ⊤ := ite_eq_left rfl

/-- The exponent of a prime in an ordinary positive integer. -/
theorem ofNat_apply {m : ℕ} (hm : m ≠ 0) (p : Nat.Primes) :
    ofNat m p = m.factorization p.val := by
  rw [ofNat, ite_eq_right hm]

/-- The empty product of prime powers represents one. -/
theorem ofNat_one : ofNat 1 = 0 := by
  funext p
  rw [ofNat_apply one_ne_zero, Nat.factorization_one]
  exact Nat.cast_zero

/-- Supernatural multiplication agrees with ordinary multiplication. -/
theorem ofNat_mul (m n : ℕ) : ofNat (m * n) = ofNat m + ofNat n := by
  funext p
  rw [Pi.add_apply]
  by_cases hm : m = 0
  · rw [hm, zero_mul, ofNat_zero, Pi.top_apply, top_add]
  by_cases hn : n = 0
  · rw [hn, mul_zero, ofNat_zero, Pi.top_apply, add_top]
  rw [ofNat_apply (mul_ne_zero hm hn), ofNat_apply hm, ofNat_apply hn,
    Nat.factorization_mul hm hn, add_apply, Nat.cast_add]

/-- Finite products are sums of prime exponents. -/
theorem ofNat_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) :
    ofNat (∏ i ∈ s, n i) = ∑ i ∈ s, ofNat (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ofNat_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ofNat_mul, ih]

/-- Comparison of exponent vectors recovers ordinary divisibility. -/
theorem ofNat_le_ofNat {m n : ℕ} : ofNat m ≤ ofNat n ↔ m ∣ n := by
  by_cases hn : n = 0
  · rw [hn, ofNat_zero]
    exact iff_of_true le_top (dvd_zero _)
  by_cases hm : m = 0
  · rw [hm, ofNat_zero, zero_dvd_iff]
    refine iff_of_false (fun h ↦ ?_) hn
    let q : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h₂ := h q
    rw [Pi.top_apply, ofNat_apply hn] at h₂
    exact ENat.natCast_ne_top _ (top_unique h₂)
  rw [← Nat.factorization_le_iff_dvd hm hn]
  constructor
  · intro h p
    by_cases hp : p.Prime
    · let q : Nat.Primes := ⟨p, hp⟩
      have he := h q
      rw [ofNat_apply hm, ofNat_apply hn] at he
      exact ENat.natCast_le_natCast.mp he
    · rw [Nat.factorization_eq_zero_of_not_prime m hp]
      exact Nat.zero_le _
  · intro h p
    rw [ofNat_apply hm, ofNat_apply hn]
    exact ENat.natCast_le_natCast.mpr (h p.val)

/-- Distinct natural numbers have distinct exponent vectors. -/
theorem ofNat_injective : Function.Injective ofNat :=
  fun _ _ h ↦ Nat.dvd_antisymm (ofNat_le_ofNat.mp h.le) (ofNat_le_ofNat.mp h.ge)

/-- A supernatural number is finite if it is represented by a positive integer. -/
def IsFinite (n : Supernatural) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ ofNat m = n

/-- Exponent vector of a possibly infinite prime power. -/
def primePower (p : Nat.Primes) (n : ℕ∞) : Supernatural :=
  fun q ↦ if q = p then n else 0

/-- In its own prime coordinate a prime power has the given exponent. -/
theorem primePower_self (p : Nat.Primes) (n : ℕ∞) : primePower p n p = n := ite_eq_left rfl

/-- A prime power has no other prime divisors. -/
theorem primePower_of_ne {p q : Nat.Primes} (h : q ≠ p) (n : ℕ∞) :
    primePower p n q = 0 := ite_eq_right h

/-- Ordinary prime powers give the corresponding supernatural numbers. -/
theorem ofNat_prime_pow (p : Nat.Primes) (n : ℕ) :
    ofNat (p.val ^ n) = primePower p n := by
  funext q
  rw [ofNat_apply (pow_ne_zero _ p.property.ne_zero), p.property.factorization_pow]
  by_cases h : q = p
  · rw [h, Finsupp.single_eq_same, primePower_self]
  · rw [Finsupp.single_eq_of_ne (fun he ↦ h (Subtype.ext he)), Nat.cast_zero,
      primePower_of_ne h]

/-- Divisibility by a prime power is detected in its prime coordinate. -/
theorem primePower_le_iff {p : Nat.Primes} {k : ℕ∞} {n : Supernatural} :
    primePower p k ≤ n ↔ k ≤ n p := by
  refine ⟨fun h ↦ (primePower_self _ _).ge.trans (h p), fun h q ↦ ?_⟩
  by_cases he : q = p
  · rwa [he, primePower_self]
  · rw [primePower_of_ne he]
    exact zero_le

/-- The set of primes occurring with nonzero exponent. -/
def primeSupport (n : Supernatural) : Set ℕ :=
  {p | ∃ hp : p.Prime, n ⟨p, hp⟩ ≠ 0}

/-- The prime support of a natural number is given by prime divisibility. -/
theorem mem_primeSupport_ofNat {m p : ℕ} :
    p ∈ (ofNat m).primeSupport ↔ p.Prime ∧ p ∣ m := by
  by_cases hm : m = 0
  · rw [hm, ofNat_zero]
    exact ⟨fun ⟨hp, _⟩ ↦ ⟨hp, dvd_zero _⟩, fun h ↦ ⟨h.1, ENat.top_ne_zero⟩⟩
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨hp, ?_⟩
    by_contra h
    apply he
    let q : Nat.Primes := ⟨p, hp⟩
    change ofNat m q = 0
    rw [ofNat_apply hm, Nat.factorization_eq_zero_of_not_dvd h, Nat.cast_zero]
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    let q : Nat.Primes := ⟨p, hp⟩
    change ofNat m q ≠ 0
    rw [ofNat_apply hm]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((hp.dvd_iff_one_le_factorization hm).mp hd))

/-- The support of a least common multiple is the union of the supports. -/
theorem primeSupport_iSup {ι : Sort*} (n : ι → Supernatural) :
    (iSup n).primeSupport = ⋃ i, (n i).primeSupport := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hp, he⟩
    let q : Nat.Primes := ⟨p, hp⟩
    change iSup n q ≠ 0 at he
    rw [iSup_apply, Ne, ENat.iSup_eq_zero] at he
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact ⟨i, hp, hi⟩
  · rintro ⟨i, hp, hi⟩
    refine ⟨hp, fun h ↦ ?_⟩
    let q : Nat.Primes := ⟨p, hp⟩
    change iSup n q = 0 at h
    rw [iSup_apply, ENat.iSup_eq_zero] at h
    exact hi (h i)

end
end Supernatural
end ProCGroups
