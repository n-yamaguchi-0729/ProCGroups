/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Crossed homomorphisms from commutator evaluation -/

@[expose] public section

universe u v

open scoped commutatorElement

namespace ProCGroups.Abelian.normalCharacterSpace

variable {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type v} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D : Subgroup G} [D.Normal] {a : G →* Kˣ}
    (hD : ∀ x y : G, ⁅x, y⁆ ∈ D) (g : G) (f : normalCharacterSpace D a)

/-- A commutator evaluates a character on the larger group.
Its restriction to the original subgroup is a scalar multiple
of the given character. -/
def commutatorValue (x : G) : K := f.val ⟨⁅g, x⁆, hD g x⟩

/-- The commutator formula is continuous. -/
theorem commutatorValue_continuous [IsTopologicalGroup G] :
    Continuous (commutatorValue hD g f) := by
  have hc : Continuous (fun x : G ↦ ⁅g, x⁆) := by
    simp only [commutatorElement_def]
    exact ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv
  exact (continuous f).comp (hc.subtype_mk (hD g))

/-- The commutator formula satisfies the crossed homomorphism identity. -/
theorem commutatorValue_mul (x y : G) :
    commutatorValue hD g f (x * y) =
      commutatorValue hD g f x + (a x : K) * commutatorValue hD g f y := by
  have he : (⟨⁅g, x * y⁆, hD g (x * y)⟩ : D) =
      ⟨⁅g, x⁆, hD g x⟩ * MulAut.conjNormal x ⟨⁅g, y⁆, hD g y⟩ := by
    apply Subtype.ext
    change ⁅g, x * y⁆ = ⁅g, x⁆ * (x * ⁅g, y⁆ * x⁻¹)
    simp only [commutatorElement_mul_right_eq_mul_conj, mul_assoc]
  unfold commutatorValue
  rw [he, mul, conj]

/-- On the original subgroup the scalar is the weight of the
first commutator entry minus one. -/
theorem commutatorValue_subgroup (x : D) :
    commutatorValue hD g f x = ((a g : K) - 1) * f.val x := by
  change f.val (MulAut.conjNormal g x * x⁻¹) = _
  rw [mul, conj, inv, sub_mul, one_mul, sub_eq_add_neg]

/-- The formula is equivariant on every subgroup killed by the weight. -/
theorem commutatorValue_conj (h x : G) (hx : a x = 1) :
    commutatorValue hD g f (h * x * h⁻¹) =
      (a h : K) * commutatorValue hD g f x := by
  have hz : commutatorValue hD g f (h * h⁻¹) = 0 := by
    rw [mul_inv_cancel]
    have he : (⟨⁅g, 1⁆, hD g 1⟩ : D) = 1 := by
      apply Subtype.ext
      change ⁅g, (1 : G)⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.mpr ((mul_one g).trans (one_mul g).symm)
    unfold commutatorValue
    rw [he, one]
  rw [commutatorValue_mul] at hz
  rw [commutatorValue_mul, commutatorValue_mul, map_mul, hx, mul_one,
    add_right_comm, hz, zero_add]

end ProCGroups.Abelian.normalCharacterSpace
