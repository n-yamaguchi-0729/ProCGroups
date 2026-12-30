/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Nilpotent

/-!
# Commuting automorphisms and central commutators

Suppose every element commutes with its image under an automorphism.
Expanding this condition at a product transfers the automorphism
between the two entries of a commutator. Expanding once more gives
centrality when the associated commutator map is surjective.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup MonoidHom
open scoped commutatorElement

variable {G : Type*} [Group G] {φ : MulAut G}

/-- Polarization of the condition that every element commutes with
its image under an automorphism. -/
theorem commutator_transfer_of_commute (hc : ∀ x : G, Commute x (φ x)) (x y : G) :
    ⁅(φ x)⁻¹, y⁆ = ⁅x⁻¹, φ y⁆ := by
  have he := (hc (x * y)).eq
  rw [map_mul] at he
  apply mul_left_cancel (a := x * φ x)
  apply mul_right_cancel (b := y * φ y)
  calc
    x * φ x * ⁅(φ x)⁻¹, y⁆ * (y * φ y) = x * y * (φ x * φ y) := by
      rw [commutatorElement_def]
      simp only [inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    _ = φ x * φ y * (x * y) := he
    _ = x * φ x * ⁅x⁻¹, φ y⁆ * (y * φ y) := by
      rw [(hc x).eq, (hc y).eq, commutatorElement_def]
      simp only [inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

private theorem commutator_expand (x z y : G) :
    ⁅(x * z)⁻¹, y⁆ = z⁻¹ * ⁅x⁻¹, y⁆ * z * ⁅z⁻¹, y⁆ := by
  simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel_left]

/-- A commuting automorphism whose commutator map is surjective forces
all commutators of the group to be central. -/
theorem commutator_mem_center_of_commute (hc : ∀ x : G, Commute x (φ x))
    (hs : Function.Surjective (commutatorMap φ)) (x y : G) : ⁅x, y⁆ ∈ center G := by
  obtain ⟨u, hu⟩ := φ.surjective x⁻¹
  refine mem_center_iff.mpr fun a ↦ ?_
  obtain ⟨z, rfl⟩ := hs a
  have he := commutator_transfer_of_commute hc (u * z) y
  rw [map_mul, commutator_expand, commutator_expand, ← commutator_transfer_of_commute hc u,
    ← commutator_transfer_of_commute hc z, hu, inv_inv, mul_right_cancel_iff] at he
  have ht := congrArg (fun b ↦ z * b * (φ z)⁻¹) he
  simpa only [commutatorMap_apply, div_eq_mul_inv, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel, mul_one] using ht

end ProCGroups
