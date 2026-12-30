/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.CommutingAutomorphism

/-!
# Automorphisms of order two or three with surjective commutator map

The norm identity is obtained by writing an element as `g / φ g`.
For order three, comparing the norms of an element and its inverse
shows that each element commutes with its image.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup MonoidHom
open scoped commutatorElement

variable {G : Type*} [Group G] {φ : MulAut G}

/-- If the commutator map of an involution is surjective, the
involution acts by inversion and the group is abelian. -/
theorem commutative_of_surjective_commutatorMap_involution
    (hs : Function.Surjective (commutatorMap φ)) (hφ : φ ^ 2 = 1) :
    IsMulCommutative G := by
  have hi (x : G) : φ x = x⁻¹ := by
    obtain ⟨g, rfl⟩ := hs x
    rw [sq] at hφ
    have he : φ (φ g) = g := congrArg (fun e : MulAut G ↦ e g) hφ
    rw [commutatorMap_apply, map_div, he, inv_div]
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have he := map_mul φ x y
  rw [hi, hi, hi, ← mul_inv_rev, inv_inj] at he
  exact he

/-- With a surjective commutator map, an automorphism of order three
commutes pointwise with the identity. -/
theorem commute_of_surjective_commutatorMap_cube
    (hs : Function.Surjective (commutatorMap φ)) (hφ : φ ^ 3 = 1) (x : G) :
    Commute x (φ x) := by
  have hn (y : G) : y * φ y * φ (φ y) = 1 := by
    obtain ⟨g, rfl⟩ := hs y
    rw [pow_succ, sq] at hφ
    have he : φ (φ (φ g)) = g := congrArg (fun e : MulAut G ↦ e g) hφ
    rw [commutatorMap_apply, map_div, map_div, he, div_mul_div_cancel,
      div_mul_div_cancel, div_self']
  have h₁ := hn x
  have h₂ := hn x⁻¹
  rw [map_inv, map_inv, ← mul_inv_rev, ← mul_inv_rev, inv_eq_one, mul_eq_one_comm] at h₂
  exact mul_right_cancel (h₁.trans h₂.symm)

/-- The group is nilpotent of class at most two if it admits an
automorphism of order three with surjective commutator map. -/
theorem nilpotent_of_surjective_commutatorMap_cube
    (hs : Function.Surjective (commutatorMap φ)) (hφ : φ ^ 3 = 1) :
    ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G ≤ 2 := by
  have ht : upperCentralSeries G 2 = ⊤ := by
    refine top_unique fun x _ ↦ mem_upperCentralSeries_succ_iff.mpr fun y ↦ ?_
    rw [upperCentralSeries_one]
    exact commutator_mem_center_of_commute (commute_of_surjective_commutatorMap_cube hs hφ)
      hs x y
  have : Group.IsNilpotent G := ⟨⟨2, ht⟩⟩
  exact ⟨this, upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp ht⟩

end ProCGroups
