/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-!
# Actual witnesses for commutation in the outer automorphism quotient

The inner automorphisms form a normal subgroup. Commutation in the actual quotient by that
subgroup is equivalent to the group-element conjugator equation used in the IA argument.
-/

@[expose] public section

namespace MulAut

/-- The subgroup of automorphisms induced by conjugation by original group elements. -/
def innerSubgroup (G : Type*) [Group G] : Subgroup (MulAut G) := (conj (G := G)).range

/-- Conjugating an inner automorphism by any automorphism is again inner. -/
instance innerSubgroup_normal (G : Type*) [Group G] : (innerSubgroup G).Normal where
  conj_mem f hf φ := by
    obtain ⟨g, rfl⟩ := hf
    refine ⟨φ g, ?_⟩
    apply MulEquiv.ext
    intro x
    simp only [conj_apply, mul_apply, map_mul, map_inv, apply_inv_self]

/-- The outer automorphism group is the actual quotient by inner automorphisms. -/
abbrev Outer (G : Type*) [Group G] := MulAut G ⧸ innerSubgroup G

/-- The actual quotient homomorphism from automorphisms to outer automorphisms. -/
def toOuter (G : Type*) [Group G] : MulAut G →* Outer G := QuotientGroup.mk' (innerSubgroup G)

/-- Outer commutation is exactly commutation up to one actual inner conjugator. -/
theorem commute_toOuter_iff {G : Type*} [Group G] (φ ψ : MulAut G) :
    Commute (toOuter G φ) (toOuter G ψ) ↔
      ∃ c : G, ∀ g : G, φ (ψ g) = c * ψ (φ g) * c⁻¹ := by
  change toOuter G φ * toOuter G ψ = toOuter G ψ * toOuter G φ ↔ _
  rw [← map_mul, ← map_mul]
  change (((φ * ψ : MulAut G) : Outer G) = ((ψ * φ : MulAut G) : Outer G)) ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c, hc⟩
    have heq : φ * ψ = conj c * (ψ * φ) := by
      rw [hc, div_eq_mul_inv]
      group
    refine ⟨c, ?_⟩
    intro g
    have h := congrArg (fun f : MulAut G => f g) heq
    simpa only [mul_apply, conj_apply] using h
  · rintro ⟨c, hc⟩
    have heq : φ * ψ = conj c * (ψ * φ) := by
      apply MulEquiv.ext
      intro g
      exact hc g
    refine ⟨c, ?_⟩
    rw [heq, div_eq_mul_inv]
    group

end MulAut
