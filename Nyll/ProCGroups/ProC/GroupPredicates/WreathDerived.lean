/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.WreathProducts
public import Mathlib.GroupTheory.Solvable

/-!
# Derived quotients in regular wreath products

For any nontrivial abelian acting group B, the derived group of
the regular wreath product A by B lies in its base. Evaluation at
the identity of B then yields an epimorphism onto A.
-/

@[expose] public section

namespace ProCGroups.WreathProducts

open SemidirectProduct
open scoped commutatorElement

universe u v

variable {A : Type u} {B : Type v} [Group A] [CommGroup B]

/-- The derived subgroup lies in the function subgroup. -/
theorem right_eq_one_of_mem_commutator
    {x : PermutationalWreathProduct A B B}
    (hx : x ∈ commutator (PermutationalWreathProduct A B B)) :
    x.right = 1 :=
  Group.Abelianization.commutator_le_ker (rightHom : PermutationalWreathProduct A B B →* B) hx

/-- Evaluating the base component of a derived element at a chosen coordinate. -/
def commutatorEval (A : Type u) {B : Type v} [Group A] [CommGroup B] (b : B) :
    commutator (PermutationalWreathProduct A B B) →* A where
  toFun x := x.val.left b
  map_one' := rfl
  map_mul' x y := by
    change (x.val * y.val).left b = x.val.left b * y.val.left b
    rw [permutationalWreathProduct_mul_left_apply,
      right_eq_one_of_mem_commutator x.property, inv_one, one_smul]

/-- A single commutator with a nontrivial translation realizes every
prescribed entry of the coefficient group. -/
theorem commutatorEval_surjective (A : Type u) (B : Type v) [Group A] [CommGroup B]
    [Nontrivial B] : Function.Surjective (commutatorEval A (1 : B)) := by
  classical
  intro a
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  let x : B → A := Pi.mulSingle 1 a
  let y : PermutationalWreathProduct A B B := inl x
  let z : PermutationalWreathProduct A B B := inr b
  refine ⟨⟨⁅y, z⁆, Subgroup.commutator_mem_commutator
    (Subgroup.mem_top y) (Subgroup.mem_top z)⟩, ?_⟩
  change (⁅y, z⁆ : PermutationalWreathProduct A B B).left 1 = a
  rw [commutatorElement_def, mul_assoc y z, mul_assoc y]
  change (inl x * (inr b * (inl x)⁻¹ * (inr b)⁻¹) :
    PermutationalWreathProduct A B B).left 1 = a
  rw [← map_inv, ← map_inv, ← inl_aut, ← map_mul, left_inl]
  change x 1 * (x (b⁻¹ • (1 : B)))⁻¹ = a
  rw [smul_eq_mul, mul_one, show x 1 = a from Pi.mulSingle_eq_same _ _,
    show x b⁻¹ = 1 from Pi.mulSingle_eq_of_ne (inv_ne_one.mpr hb) _,
    inv_one, mul_one]

end ProCGroups.WreathProducts
