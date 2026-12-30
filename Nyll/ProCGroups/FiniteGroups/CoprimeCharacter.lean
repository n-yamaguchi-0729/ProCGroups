/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.IntegralTrace
public import Nyll.ProCGroups.FiniteGroups.CharacterClassSum

/-!
# The coprime character lemma

If the degree is coprime to a conjugacy class size, the character
vanishes there or the entire class acts by scalars.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Module Representation

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ] (g : G)

/-- The normalized value of an irreducible character is integral
when its degree is coprime to the size of the class. -/
theorem isIntegral_normalized_character
    (hc : (finrank ℂ V).Coprime (Subgroup.centralizer {g}).index) :
    IsIntegral ℤ (ρ.character g / finrank ℂ V) := by
  obtain ⟨z, hz, he⟩ := exists_central_character ρ g
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  have he' : (a : ℂ) * (finrank ℂ V : ℂ) + b * (Subgroup.centralizer {g}).index = 1 := by
    exact_mod_cast hab
  have hi (x : ℤ) : IsIntegral ℤ (x : ℂ) := isIntegral_algebraMap (x := x)
  by_cases hv : (finrank ℂ V : ℂ) = 0
  · rw [hv, div_zero]
    exact isIntegral_zero
  have ht : ρ.character g / finrank ℂ V = a * ρ.character g + b * z := by
    rw [div_eq_iff hv, add_mul, mul_assoc _ z, mul_comm z, ← he, ← mul_assoc _ _
      (ρ.character g), mul_comm (a * ρ.character g), ← mul_assoc, mul_comm _ (a : ℂ),
      ← add_mul, he', one_mul]
  rw [ht]
  exact ((hi a).mul (isIntegral_character ρ g)).add ((hi b).mul hz)

/-- **Burnside's character lemma.** A nonzero value on a conjugacy
class of size coprime to the degree forces a scalar operator. -/
theorem scalar_of_coprime_class
    (hc : (finrank ℂ V).Coprime (Subgroup.centralizer {g}).index)
    (hn : ρ.character g ≠ 0) :
    ρ g = algebraMap ℂ (End ℂ V) (ρ.character g / finrank ℂ V) := by
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by
    intro h
    have h0 := Nat.cast_eq_zero.mp h
    have ht : (⊤ : Submodule ℂ V) = ⊥ :=
      Submodule.finrank_eq_zero.mp ((finrank_top _ _).trans h0)
    exact top_ne_bot (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective ht)
  apply scalar_of_integral_normalized_trace (orderOf_pos g).ne' _
    _ (div_ne_zero hn hd) (isIntegral_normalized_character ρ g hc)
  · rw [← map_pow, pow_orderOf_eq_one, map_one]
  · rw [mul_div_cancel₀ _ hd]
    rfl

end ProCGroups.FiniteGroups
