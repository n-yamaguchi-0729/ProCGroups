/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterPairing
import Mathlib.Tactic.Linarith

/-!
# Recognizing irreducible complex characters

The regular character detects a nonzero degree. A function of norm one
and positive degree with integral pairings is already an irreducible
character if it intertwines inversion and conjugation.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module
open scoped ComplexConjugate

universe u

variable {G : Type u} [Group G]

/-- A character realized on an irreducible complex representation
in the same universe as the group. -/
def IsIrreducibleCharacter (χ : G → ℂ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), IsIrreducible ρ ∧ ρ.character = χ

/-- An irreducible character has positive degree. -/
theorem IsIrreducibleCharacter.degree_pos {χ : G → ℂ} (hχ : IsIrreducibleCharacter χ) :
    0 < (χ 1).re := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  have hn : 0 < finrank ℂ V := by
    by_contra! he
    have ht : (⊤ : Submodule ℂ V) = ⊥ :=
      Submodule.finrank_eq_zero.mp ((finrank_top _ _).trans (Nat.eq_zero_of_le_zero he))
    exact top_ne_bot (α := Subrepresentation ρ) (Subrepresentation.toSubmodule_injective ht)
  rw [char_one, Complex.natCast_re]
  exact Nat.cast_pos.mpr hn

variable [Finite G]

/-- An additive property that fails for the regular character must
fail for some irreducible character. -/
theorem exists_irreducible_of_not_regular (P : (G → ℂ) → Prop) (zero : P 0)
    (add : ∀ f h, P f → P h → P (f + h)) (hn : ¬P (leftRegular ℂ G).character) :
    ∃ χ : G → ℂ, IsIrreducibleCharacter χ ∧ ¬P χ := by
  by_contra! h
  apply hn
  apply character_induction P zero add
  intro W hW hM hD σ hσ
  exact h σ.character ⟨W, hW, hM, hD, σ, hσ, rfl⟩

/-- Irreducible characters separate nonidentity elements from the identity. -/
theorem exists_irreducible_separating {g : G} (hg : g ≠ 1) :
    ∃ χ : G → ℂ, IsIrreducibleCharacter χ ∧ χ g ≠ χ 1 := by
  apply exists_irreducible_of_not_regular (fun f ↦ f g = f 1) rfl
  · intro f h hf hh
    rw [Pi.add_apply, Pi.add_apply, hf, hh]
  · rw [regular_character_eq_zero hg, regular_character_one]
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne').symm

variable [Fintype G]

open characterPairing

/-- A function nonzero at the identity has a nonzero pairing
with an irreducible character. -/
theorem exists_irreducible_pairing_ne_zero {f : G → ℂ} (he : f 1 ≠ 0) :
    ∃ χ : G → ℂ, IsIrreducibleCharacter χ ∧ characterPairing f χ ≠ 0 := by
  apply exists_irreducible_of_not_regular (fun g ↦ characterPairing f g = 0)
  · simp only [characterPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · intro g h hg hh
    rw [characterPairing.comm, add, comm g f, comm h f, hg, hh, add_zero]
  · rwa [regular]

/-- The integral pairing criterion for an irreducible character. -/
theorem isIrreducibleCharacter_of_pairings {f : G → ℂ}
    (hi : ∀ a, f a⁻¹ = conj (f a)) (hd : 0 < (f 1).re) (hn : characterPairing f f = 1)
    (hint : ∀ χ, IsIrreducibleCharacter χ → ∃ z : ℤ, characterPairing f χ = z) :
    IsIrreducibleCharacter f := by
  obtain ⟨χ, hχ, he⟩ := exists_irreducible_pairing_ne_zero (f := f)
    (fun h ↦ hd.ne' (by rw [h, Complex.zero_re]))
  obtain ⟨z, hz⟩ := hint χ hχ
  have hd' := hχ.degree_pos
  have hi' : ∀ a, χ a⁻¹ = conj (χ a) := by
    obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
    exact character_inv ρ
  have hn' : characterPairing χ χ = 1 := by
    obtain ⟨_, _, _, _, ρ, _, rfl⟩ := hχ
    exact irred ρ
  have hne : z ≠ 0 := fun h ↦ he (by rw [hz, h, Int.cast_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have hh : f + χ = 0 := by
      apply eq_zero_of_nonpos _ (fun a ↦ by rw [Pi.add_apply, Pi.add_apply, hi, hi', map_add])
      rw [add, comm f, comm χ, add, add, comm χ f, hn, hn', hz]
      simp only [Complex.add_re, Complex.one_re, Complex.intCast_re]
      linarith
    have hr := congrArg Complex.re (congrFun hh 1)
    rw [Pi.add_apply, Complex.add_re, Pi.zero_apply, Complex.zero_re] at hr
    exact (add_pos hd hd').ne' hr |>.elim
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast Int.add_one_le_of_lt h
    have hh : f - χ = 0 := by
      apply eq_zero_of_nonpos _ (fun a ↦ by rw [Pi.sub_apply, Pi.sub_apply, hi, hi', map_sub])
      rw [sub, comm f, comm χ, sub, sub, comm χ f, hn, hn', hz]
      simp only [Complex.sub_re, Complex.one_re, Complex.intCast_re]
      linarith
    exact (sub_eq_zero.mp hh).symm ▸ hχ

end ProCGroups.FiniteGroups
