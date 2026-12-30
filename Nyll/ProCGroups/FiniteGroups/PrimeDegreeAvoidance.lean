/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.RegularCharacter
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# A nontrivial character of degree prime to a given prime

At a nonidentity element the contribution of the nontrivial characters
is minus one. Dividing by a prime cannot give an algebraic integer.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ}

private theorem not_isIntegral_inverse_prime (hp : p.Prime) :
    ¬IsIntegral ℤ (1 / (p : ℂ)) := by
  intro hi
  have hq : IsIntegral ℤ (1 / (p : ℚ)) :=
    (isIntegral_ratCast_iff (K := ℂ)).mp (by rwa [Rat.cast_div, Rat.cast_one, Rat.cast_natCast])
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (z : ℚ) = 1 / p at hz
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero), mul_comm] at hz
  have hd : (p : ℤ) ∣ (↑(1 : ℕ) : ℤ) := ⟨z, by exact_mod_cast hz.symm⟩
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

/-- For any prime and any nonidentity element some nontrivial
irreducible character of degree prime to that prime does not vanish there. -/
theorem exists_irreducible_prime_to (hp : p.Prime) {g : G} (hg : g ≠ 1) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), IsIrreducible ρ ∧ ρ.character ≠ 1 ∧
      ¬p ∣ finrank ℂ V ∧ ρ.character g ≠ 0 := by
  obtain ⟨s, hs, hsum⟩ := nontrivial_character_sum G
  by_contra! hn
  apply not_isIntegral_inverse_prime hp
  have hi : IsIntegral ℤ (∑ χ ∈ s, χ 1 * χ g / p) := by
    apply IsIntegral.sum
    intro χ hχ
    obtain ⟨⟨V, ha, hb, hd, ρ, hρ, rfl⟩, hne⟩ := hs χ hχ
    by_cases h : p ∣ finrank ℂ V
    · obtain ⟨d, he⟩ := h
      rw [char_one, he, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr hp.ne_zero)]
      have hd' : IsIntegral ℤ (d : ℂ) := by
        simpa only [eq_intCast, Int.cast_natCast] using
          (isIntegral_algebraMap (A := ℂ) (x := (d : ℤ)))
      exact hd'.mul (isIntegral_character ρ g)
    · rw [hn V ha hb hd ρ hρ hne h, mul_zero, zero_div]
      exact isIntegral_zero
  rw [← Finset.sum_div, hsum g hg, neg_div] at hi
  exact (neg_neg (1 / (p : ℂ))) ▸ hi.neg

end ProCGroups.FiniteGroups
