/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Group.Conj

/-! # Subgroups of a finite group meeting every conjugacy class -/

public section

/-- A subgroup meeting every conjugacy class of a finite group is the whole group.
Conjugating by representatives of its left cosets gives a surjection between
sets of equal cardinality. The fibre over the identity contains all cosets. -/
theorem Subgroup.eq_top_of_forall_isConj {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ g : G, ∃ x ∈ H, IsConj x g) : H = ⊤ := by
  let f : (G ⧸ H) × H → G := fun z ↦ z.1.out * (z.2 : G) * z.1.out⁻¹
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨x, hx, hconj⟩ := h g
    obtain ⟨a, rfl⟩ := isConj_iff.mp hconj
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul H a
    refine ⟨(QuotientGroup.mk a, y⁻¹ * ⟨x, hx⟩ * y), ?_⟩
    change (QuotientGroup.mk a : G ⧸ H).out * ((y : G)⁻¹ * x * y) *
      (QuotientGroup.mk a : G ⧸ H).out⁻¹ = _
    rw [hy, mul_inv_rev, mul_assoc a, ← mul_assoc (y : G), mul_inv_cancel_left,
      mul_assoc, ← mul_assoc _ _ a⁻¹, mul_assoc x, mul_inv_cancel, mul_one, ← mul_assoc]
  have hi : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv
      Subgroup.groupEquivQuotientProdSubgroup.symm).mpr hs
  apply top_unique
  intro a _
  apply QuotientGroup.mk_eq_one_iff.mp
  have he : f (QuotientGroup.mk a, 1) = f (QuotientGroup.mk (1 : G), 1) := by
    simp only [f, Subgroup.coe_one, mul_one, mul_inv_cancel]
  exact congrArg Prod.fst (hi he)
