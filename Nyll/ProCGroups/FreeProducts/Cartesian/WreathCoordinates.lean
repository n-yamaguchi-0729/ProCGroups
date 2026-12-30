/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.WreathProducts

/-!
# Reading commutator values in a regular wreath product

Twist one copy of the acting group by a function on that group.
The coordinate of a mixed commutator then reads off the value of
the function at the product of two commuting arguments.
-/

@[expose] public section

namespace ProCGroups.FreeProducts

open WreathProducts

universe u v w

variable {Q : Type u} [Group Q] [TopologicalSpace Q]
    {R : Type v} [Group R] [TopologicalSpace R] [DiscreteTopology R]

/-- The section of the regular wreath product given by a
coboundary. -/
def twistedSection (t : R → Q) : R →ₜ* PermutationalWreathProduct Q R R where
  toFun x := ⟨fun r ↦ t r * (t (x⁻¹ * r))⁻¹, x⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext r
    change t r * (t ((1 : R)⁻¹ * r))⁻¹ = 1
    rw [inv_one, one_mul, mul_inv_cancel]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    funext r
    change t r * (t ((x * y)⁻¹ * r))⁻¹ =
      t r * (t (x⁻¹ * r))⁻¹ * (t (x⁻¹ * r) * (t (y⁻¹ * (x⁻¹ * r)))⁻¹)
    rw [mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left]
  continuous_toFun := continuous_of_discreteTopology

/-- Coordinates of the twisted section. -/
theorem twistedSection_left (t : R → Q) (x r : R) :
    (twistedSection t x).left r = t r * (t (x⁻¹ * r))⁻¹ := rfl

/-- The twisted section projects to the identity. -/
theorem twistedSection_right (t : R → Q) (x : R) :
    (twistedSection t x).right = x := rfl

/-- The mixed commutator realizes the prescribed value if both
axis values and the origin are trivial. -/
theorem mixed_commutator_left (t : R → Q) {x y : R} (h : Commute x y)
    (ht : t 1 = 1) (hx : t x = 1) (hy : t y = 1) :
    let a := twistedSection t x
    let b : PermutationalWreathProduct Q R R := SemidirectProduct.inr y
    (a⁻¹ * b⁻¹ * a * b).left 1 = t (x * y) := by
  have hb : (SemidirectProduct.inr y : PermutationalWreathProduct Q R R).right = y := rfl
  simp only [permutationalWreathProduct_mul_left_apply, permutationalWreathProduct_inv_left_apply,
    permutationalWreathProduct_inr_left_apply, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, twistedSection_right, twistedSection_left, hb,
    smul_eq_mul, mul_one, one_mul, inv_one, mul_inv_rev, inv_inv, inv_mul_cancel,
    ← h.eq, inv_mul_cancel_left, ht, hx, hy]

/-- Evaluation of a coordinate is a continuous homomorphism on
any subgroup mapped into the base of a wreath product. -/
def coordinateOnKernel {F : Type w} [Group F] [TopologicalSpace F]
    (f : F →ₜ* PermutationalWreathProduct Q R R) (K : Subgroup F)
    (hk : ∀ x ∈ K, (f x).right = 1) (r : R) : K →ₜ* Q where
  toFun x := (f x).left r
  map_one' := by rw [Subgroup.coe_one, map_one]; rfl
  map_mul' x y := by
    rw [Subgroup.coe_mul, map_mul, permutationalWreathProduct_mul_left_apply, hk _ x.property,
      inv_one, one_smul]
  continuous_toFun := (continuous_permutationalWreathProduct_left_apply r).comp
    (f.continuous.comp continuous_subtypeVal)

end ProCGroups.FreeProducts
