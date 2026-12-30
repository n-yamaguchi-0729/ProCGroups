/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Induction on complex characters of finite groups

An additive property of characters can be proved on irreducible
representations using invariant complements and additivity of trace.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module

universe u v

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The character of a direct sum is the sum of the two characters. -/
theorem character_add_of_isCompl {ρ : Representation ℂ G V} {U W : Subrepresentation ρ}
    (h : IsCompl U W) :
    ρ.character = U.toRepresentation.character + W.toRepresentation.character := by
  have hp : IsCompl U.toSubmodule W.toSubmodule := IsCompl.of_eq
    (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    (congrArg Subrepresentation.toSubmodule h.sup_eq_top)
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule W.toSubmodule hp
  funext g
  let f := (U.toRepresentation g).prodMap (W.toRepresentation g)
  have he : e.conj f = ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    change e (f (e.symm (e (a, b)))) = _
    rw [e.symm_apply_apply]
    exact (map_add (ρ g) a.val b.val).symm
  unfold character
  rw [← he, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

variable [Finite G]

private theorem character_induction_aux (P : (G → ℂ) → Prop) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (irred : ∀ (W : Type v) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [IsIrreducible σ], P σ.character)
    (n : ℕ) (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hn : finrank ℂ V = n) (ρ : Representation ℂ G V) : P ρ.character := by
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hv =>
      have he : ρ.character = 0 := by
        funext g
        rw [character, Subsingleton.elim (ρ g) 0, map_zero]
        rfl
      exact he.symm ▸ zero
    | inr hv =>
      have : Nontrivial (Subrepresentation ρ) :=
        ⟨⊥, ⊤, fun he ↦ bot_ne_top (α := Submodule ℂ V)
          (congrArg Subrepresentation.toSubmodule he)⟩
      by_cases hs : ∀ U : Subrepresentation ρ, U = ⊥ ∨ U = ⊤
      · have : IsIrreducible ρ := ⟨hs⟩
        exact irred V ρ
      push Not at hs
      obtain ⟨U, hu, hu'⟩ := hs
      obtain ⟨W, hw⟩ := exists_isCompl U
      have hw' : W ≠ ⊤ := fun he ↦ hu (by simpa only [he, inf_top_eq] using hw.inf_eq_bot)
      rw [character_add_of_isCompl hw]
      apply add
      · have hlt := Submodule.finrank_lt (show U.toSubmodule ≠ ⊤ from
          fun he ↦ hu' (Subrepresentation.toSubmodule_injective he))
        exact ih _ (hlt.trans_eq hn) _ rfl U.toRepresentation
      · have hlt := Submodule.finrank_lt (show W.toSubmodule ≠ ⊤ from
          fun he ↦ hw' (Subrepresentation.toSubmodule_injective he))
        exact ih _ (hlt.trans_eq hn) _ rfl W.toRepresentation

/-- Additive induction on finite-dimensional complex characters. -/
theorem character_induction (P : (G → ℂ) → Prop) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (irred : ∀ (W : Type v) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [IsIrreducible σ], P σ.character)
    (ρ : Representation ℂ G V) : P ρ.character :=
  character_induction_aux P zero add irred _ V rfl ρ

end ProCGroups.FiniteGroups
