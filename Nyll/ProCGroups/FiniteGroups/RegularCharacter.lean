/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterOrthogonality

/-!
# Expansion of the regular character

Every irreducible character occurs with multiplicity its degree.
Removing the trivial summand gives a relation at each nonidentity element.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module Finset

variable (G : Type*) [Group G] [Finite G]

/-- A finite expansion of the regular character in irreducible
characters, weighted by their degrees. -/
theorem regular_character_expansion :
    ∃ s : Finset (G → ℂ), 1 ∈ s ∧ (∀ χ ∈ s, IsIrreducibleCharacter χ) ∧
    ∀ g, (leftRegular ℂ G).character g = ∑ χ ∈ s, χ 1 * χ g := by
  classical
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨s, hs, he⟩ := exists_character_expansion (leftRegular ℂ G)
  have ht : ∀ χ ∈ insert 1 s, IsIrreducibleCharacter χ := by
    intro χ h
    rcases mem_insert.mp h with rfl | h
    · exact isIrreducibleCharacter_one
    · exact hs χ h
  specialize he _ (subset_insert 1 s) ht
  refine ⟨_, mem_insert_self _ _, ht, fun g ↦ ?_⟩
  rw [he, Finset.sum_apply]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, characterPairing.comm, characterPairing.regular]

/-- Off the identity, the weighted sum of the nontrivial irreducible
characters is minus one. -/
theorem nontrivial_character_sum :
    ∃ s : Finset (G → ℂ), (∀ χ ∈ s, IsIrreducibleCharacter χ ∧ χ ≠ 1) ∧
    ∀ g, g ≠ 1 → ∑ χ ∈ s, χ 1 * χ g = -1 := by
  classical
  obtain ⟨s, h1, hs, he⟩ := regular_character_expansion G
  refine ⟨s.erase 1, fun χ h ↦ ⟨hs χ (mem_of_mem_erase h), ne_of_mem_erase h⟩, fun g hg ↦ ?_⟩
  have he' := he g
  rw [regular_character_eq_zero hg, ← sum_erase_add _ _ h1, Pi.one_apply, Pi.one_apply,
    one_mul] at he'
  exact eq_neg_of_add_eq_zero_left he'.symm

end ProCGroups.FiniteGroups
