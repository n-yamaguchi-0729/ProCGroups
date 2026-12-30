/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterInversion

/-!
# The normalized pairing of complex class functions

We use inversion in the second variable. On finite group characters
this agrees with complex conjugation.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module
open scoped ComplexConjugate

variable {G : Type*} [Group G] [Fintype G]

/-- Bilinear form on functions on a finite group, specialized to characters below. -/
noncomputable def characterPairing (f h : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, f g * h g⁻¹

namespace characterPairing

variable (f h k : G → ℂ)

/-- Inversion of the summation variable gives symmetry. -/
theorem comm : characterPairing f h = characterPairing h f := by
  apply congrArg ((Nat.card G : ℂ)⁻¹ * ·)
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g
  rw [Equiv.inv_apply, inv_inv, mul_comm]

/-- Additivity in the first variable. -/
theorem add : characterPairing (f + h) k = characterPairing f k + characterPairing h k := by
  simp only [characterPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtraction in the first variable. -/
theorem sub : characterPairing (f - h) k = characterPairing f k - characterPairing h k := by
  simp only [characterPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Constants can be pulled through the pairing. -/
theorem smul (z : ℂ) : characterPairing (z • f) h = z * characterPairing f h := by
  simp only [characterPairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm]

/-- The degree is the pairing with the regular character. -/
theorem regular : characterPairing f (leftRegular ℂ G).character = f 1 := by
  unfold characterPairing
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _), inv_one, regular_character_one,
    mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one]
  intro a _ ha
  rw [regular_character_eq_zero (inv_ne_one.mpr ha), mul_zero]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Pairing two characters computes the dimension of the intertwiner space. -/
theorem characters (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    characterPairing ρ.character σ.character = finrank ℂ (IntertwiningMap σ ρ) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact card_inv_mul_sum_char_mul_char_eq_finrank σ ρ

/-- Irreducible characters have norm one. -/
theorem irred (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    characterPairing ρ.character ρ.character = 1 := by
  rw [characters, IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]

/-- Pairing with the trivial character computes the rank of invariants. -/
theorem one (ρ : Representation ℂ G V) :
    characterPairing ρ.character 1 = finrank ℂ (invariants ρ) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simp only [characterPairing, Pi.one_apply, mul_one]
  exact card_inv_mul_sum_char_eq_finrank ρ

/-- Vanishing criterion for functions which send inversion to complex conjugation. -/
theorem eq_zero_of_nonpos (hi : ∀ g, f g⁻¹ = conj (f g))
    (h : (characterPairing f f).re ≤ 0) : f = 0 := by
  have he : characterPairing f f =
      ((Nat.card G : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) : ℝ) := by
    simp only [characterPairing, hi, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [he, Complex.ofReal_re] at h
  have hp : 0 < (Nat.card G : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  have hz : ∑ g, Complex.normSq (f g) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right h hp) (Finset.sum_nonneg fun g _ ↦ Complex.normSq_nonneg _)
  funext g
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ Complex.normSq_nonneg (f a))).mp hz g (Finset.mem_univ _))

end characterPairing

end ProCGroups.FiniteGroups
