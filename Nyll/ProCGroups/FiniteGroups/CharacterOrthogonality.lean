/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterRecognition

/-!
# Orthogonality and finite Fourier expansion of characters

We allow a finite superset of the constituents when expanding a
character. This avoids choosing a transversal of representation spaces.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module Finset

universe u

variable {G : Type u} [Group G] {χ ψ : G → ℂ}

/-- The trivial character is irreducible. -/
theorem isIrreducibleCharacter_one [Finite G] : IsIrreducibleCharacter (1 : G → ℂ) := by
  let : Fintype G := Fintype.ofFinite _
  apply isIrreducibleCharacter_of_pairings
  · exact fun _ ↦ (map_one _).symm
  · exact Complex.one_re.symm ▸ zero_lt_one
  · simp only [characterPairing, Pi.one_apply, mul_one, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · rintro _ ⟨V, _, _, _, ρ, _, rfl⟩
    refine ⟨finrank ℂ ρ.invariants, ?_⟩
    rw [characterPairing.comm, characterPairing.one, Int.cast_natCast]

variable [Fintype G]

namespace IsIrreducibleCharacter

/-- Distinct irreducible characters are orthogonal. -/
theorem pairing_eq_zero (hχ : IsIrreducibleCharacter χ) (hψ : IsIrreducibleCharacter ψ)
    (hne : χ ≠ ψ) : characterPairing χ ψ = 0 := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  obtain ⟨W, _, _, _, σ, _, rfl⟩ := hψ
  have : IsEmpty (Representation.Equiv σ ρ) := ⟨fun e ↦ hne (char_iso e).symm⟩
  rw [characterPairing.characters, finrank_zero_of_subsingleton, Nat.cast_zero]

/-- Each irreducible character has pairing one with itself. -/
theorem pairing_self (hχ : IsIrreducibleCharacter χ) : characterPairing χ χ = 1 := by
  obtain ⟨V, _, _, _, ρ, _, rfl⟩ := hχ
  exact characterPairing.irred ρ

end IsIrreducibleCharacter

/-- Finite character expansion with the pairing as coefficients. -/
theorem exists_character_expansion {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ s : Finset (G → ℂ), (∀ χ ∈ s, IsIrreducibleCharacter χ) ∧
      ∀ t : Finset (G → ℂ), s ⊆ t → (∀ χ ∈ t, IsIrreducibleCharacter χ) →
      ρ.character = ∑ χ ∈ t, characterPairing ρ.character χ • χ := by
  classical
  refine character_induction (fun f ↦ ∃ s : Finset (G → ℂ),
    (∀ χ ∈ s, IsIrreducibleCharacter χ) ∧ ∀ t : Finset (G → ℂ),
      s ⊆ t → (∀ χ ∈ t, IsIrreducibleCharacter χ) →
      f = ∑ χ ∈ t, characterPairing f χ • χ) ?_ ?_ ?_ ρ
  · refine ⟨∅, fun _ h ↦ (notMem_empty _ h).elim, fun t _ _ ↦ ?_⟩
    simp only [characterPairing, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_smul]
  · rintro f g ⟨s, hs, hf⟩ ⟨r, hr, hg⟩
    refine ⟨s ∪ r, fun χ h ↦ (mem_union.mp h).elim (hs χ) (hr χ), fun t ht h ↦ ?_⟩
    simp only [characterPairing.add, add_smul, sum_add_distrib]
    exact congrArg₂ (· + ·) (hf t (union_subset_iff.mp ht).1 h)
      (hg t (union_subset_iff.mp ht).2 h)
  · intro W hW hM hD σ hσ
    have hi : IsIrreducibleCharacter σ.character := ⟨W, hW, hM, hD, σ, hσ, rfl⟩
    refine ⟨{σ.character}, fun _ h ↦ (mem_singleton.mp h).symm ▸ hi, fun t ht h ↦ ?_⟩
    rw [sum_eq_single_of_mem σ.character (ht (mem_singleton_self _)), hi.pairing_self,
      one_smul]
    exact fun ψ hψ hn ↦ by rw [hi.pairing_eq_zero (h ψ hψ) hn.symm, zero_smul]

end ProCGroups.FiniteGroups
