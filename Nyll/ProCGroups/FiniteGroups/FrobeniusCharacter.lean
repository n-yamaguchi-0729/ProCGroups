/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusExtension
public import Nyll.ProCGroups.FiniteGroups.CharacterRecognition

/-!
# Extending irreducible characters from an isolated subgroup

The induced class function with degree correction is an actual
irreducible character. Its representation is trivial on each cyclic
subgroup contained in the Frobenius kernel set.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module
open scoped ComplexConjugate

variable {G : Type*} [Group G] [Fintype G] {H : Subgroup G}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Pairing the Frobenius extension of a character with any character
yields an integer. -/
theorem frobeniusExtension.integral (ρ : Representation ℂ H V) (σ : Representation ℂ G W) :
    ∃ z : ℤ, characterPairing (frobeniusExtension ρ.character) σ.character = z := by
  let : Fintype H := Fintype.ofFinite H
  let τ : Representation ℂ H W := σ.comp H.subtype
  refine ⟨finrank ℂ V * (finrank ℂ σ.invariants : ℤ) +
    (finrank ℂ (IntertwiningMap τ ρ) - (finrank ℂ V : ℤ) * finrank ℂ τ.invariants), ?_⟩
  rw [pairing ρ.character _ σ.char_conj, show σ.character ∘ H.subtype = τ.character from rfl,
    characterPairing.comm 1, characterPairing.comm 1, characterPairing.one,
    characterPairing.one, characterPairing.characters, char_one]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

/-- Frobenius extension preserves irreducible characters. -/
theorem IsIrreducibleCharacter.frobeniusExtension {χ : H → ℂ}
    (hχ : IsIrreducibleCharacter χ) (h : IsIsolatedSubgroup H) :
    IsIrreducibleCharacter (frobeniusExtension χ) := by
  let : Fintype H := Fintype.ofFinite H
  have hd := hχ.degree_pos
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hχ
  apply isIrreducibleCharacter_of_pairings
  · exact frobeniusExtension.inv _ h ρ.char_conj (character_inv ρ)
  · rwa [frobeniusExtension.kernelSet _ (one_mem_frobeniusKernelSet H)]
  · rw [frobeniusExtension.isometry _ h _ ρ.char_conj, characterPairing.irred]
  · rintro _ ⟨W, _, _, _, σ, _, rfl⟩
    exact frobeniusExtension.integral ρ σ

omit [Fintype G] in
/-- A representation is trivial on a finite subgroup if the character
takes its degree there. This follows by averaging over the subgroup. -/
theorem trivial_on_of_char_eq [Finite H] (ρ : Representation ℂ G V)
    (hc : ∀ x ∈ H, ρ.character x = ρ.character 1) (x : G) (hx : x ∈ H) :
    ρ x = 1 := by
  let : Fintype H := Fintype.ofFinite H
  let σ : Representation ℂ H V := ρ.comp H.subtype
  have he : ∀ a, σ.character a = ρ.character 1 := fun a ↦ hc a.val a.property
  have ht : σ.invariants = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply Nat.cast_injective (R := ℂ)
    rw [← characterPairing.one, characterPairing]
    simp only [Pi.one_apply, mul_one, he, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_eq_nat_card, char_one]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact LinearMap.ext fun v ↦ (σ.mem_invariants v).mp
    (show v ∈ σ.invariants by rw [ht]; exact Submodule.mem_top) ⟨x, hx⟩

/-- Each representation realizing the extended character kills the
entire Frobenius kernel set. -/
theorem trivial_on_frobeniusKernelSet (h : IsIsolatedSubgroup H)
    {f : H → ℂ} {ρ : Representation ℂ G V} (he : ρ.character = frobeniusExtension f)
    {x : G} (hx : x ∈ frobeniusKernelSet H) : ρ x = 1 := by
  refine trivial_on_of_char_eq ρ ?_ x (Subgroup.mem_zpowers x)
  intro a ha
  rw [he, frobeniusExtension.kernelSet _ (h.zpowers_subset hx ha),
    frobeniusExtension.kernelSet _ (one_mem_frobeniusKernelSet H)]

end ProCGroups.FiniteGroups
