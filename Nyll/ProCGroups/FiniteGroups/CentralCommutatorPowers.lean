/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.MaximalAbelianNormal
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Adjusting a lift in a finite p-group

A central commutator produces a binomial correction in the power
formula. For odd primes the correction vanishes if the commutator
has order dividing p.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

variable {P : Type*} [Group P] {x y c : P} {p : ℕ} [hp : Fact p.Prime]

/-- Collect the powers when the two factors commute modulo the center. -/
theorem mul_pow_of_central_commutator (hc : c ∈ center P) (he : y * x = c * (x * y))
    (n : ℕ) : (x * y) ^ n = c ^ n.choose 2 * (x ^ n * y ^ n) := by
  have hcy : Commute y c := mem_center_iff.mp hc y
  have ht (m : ℕ) : y ^ m * x = c ^ m * (x * y ^ m) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul, mul_one]
    | succ m ih =>
      rw [pow_succ' y, mul_assoc, ih, (hcy.pow_right m).left_comm, ← mul_assoc y, he,
        pow_succ c, mul_assoc (c ^ m), mul_assoc c, mul_assoc x]
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, Nat.choose_zero_succ, pow_zero, one_mul, one_mul]
  | succ n ih =>
    have hm : Commute (x ^ n) (c ^ n) := mem_center_iff.mp (pow_mem hc n) _
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add,
      mul_assoc (c ^ n.choose 2), mul_assoc (c ^ n.choose 2), mul_assoc (x ^ n),
      ← mul_assoc (y ^ n), ht, mul_assoc (c ^ n), hm.left_comm, pow_succ x, pow_succ y,
      mul_assoc x, mul_assoc (x ^ n)]

variable [Finite P]

/-- Every p-th root of unity in a p-group with a unique subgroup
of order p is central. -/
theorem HasCyclicPrimeTorsion.mem_center (h : HasCyclicPrimeTorsion p P)
    (hP : IsPGroup p P) (hx : x ^ p = 1) : x ∈ center P := by
  by_cases hn : x = 1
  · rw [hn]
    exact one_mem _
  have : Nontrivial P := ⟨x, 1, hn⟩
  have : Nontrivial (center P) := hP.center_nontrivial
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p
    ((hP.to_subgroup (center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨htp, ht'⟩ := orderOf_eq_prime_iff.mp ht
  exact (zpowers_le.mpr t.property) (h _ _ hx (congrArg Subtype.val htp)
    (fun he ↦ ht' (Subtype.ext he)))

/-- In a finite cyclic p-group every proper subgroup consists of p-th powers. -/
theorem exists_pow_of_not_generator [IsCyclic P] (hP : IsPGroup p P)
    (hx : zpowers x ≠ ⊤) : ∃ b : P, b ^ p = x := by
  let : CommGroup P := { mul_comm := fun _ _ ↦ mul_comm' _ _ }
  obtain ⟨M, hm, hle⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left hx
  have he := hP.isCoatom_iff_index_eq_prime.mp hm
  have hpow : M ≤ (powMonoidHom (α := P) p).range :=
    IsCyclic.subgroup_le_iff_index_dvd.mpr (by
      rw [he, IsCyclic.index_powMonoidHom_range]
      exact Nat.gcd_dvd_right _ _)
  exact hpow (hle (mem_zpowers x))

end ProCGroups.FiniteGroups
