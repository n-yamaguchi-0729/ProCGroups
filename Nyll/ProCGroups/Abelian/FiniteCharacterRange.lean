/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Characters in the presence of a finite degree-zero subgroup -/

public section

namespace ProCGroups.Abelian

variable {A : Type*} [AddCommGroup A]

local notation "T" => AddCircle (1 : ℚ)

/-- Every rational point of the circle has finite additive order. -/
theorem isAddTorsion_rationalCircle : IsAddTorsion T := by
  intro z
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) z
  apply addOrderOf_pos_iff.mp
  have he := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)
  rw [Rat.cast_id, mul_one] at he
  exact he.symm ▸ q.den_pos

/-- Integral degree with finite kernel forces every torsion-valued
homomorphism to have finite range. Lift one generator of the degree image,
then add the finitely many images of degree-zero classes. -/
theorem finite_range_of_torsion_values {C : Type*} [AddCommGroup C]
    (d : A →+ ℤ) [Finite d.ker] (χ : A →+ C) (hχ : ∀ a, IsOfFinAddOrder (χ a)) :
    Finite χ.range := by
  obtain ⟨u, hu⟩ := exists_zsmul_surjective d.range
  obtain ⟨t, ht⟩ := u.property
  let D := AddSubgroup.zmultiples (χ t)
  have : Finite D := (hχ t).finite_zmultiples
  let g (x : d.ker × D) := χ x.1.val + x.2.val
  have h : Set.range χ ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hu (d.rangeRestrict x)
    have he : n • d t = d x := by
      rw [ht]
      exact congrArg Subtype.val hn
    have hk : x - n • t ∈ d.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, he, sub_self]
    refine ⟨(⟨_, hk⟩, ⟨n • χ t, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩), ?_⟩
    change χ (x - n • t) + n • χ t = χ x
    rw [map_sub, map_zsmul, sub_add_cancel]
  exact ((Set.finite_range g).subset h).to_subtype

/-- Every rational-circle character has finite image if the kernel
of the integral degree map is finite. -/
theorem finite_range_of_finite_degree_ker (d : A →+ ℤ) [Finite d.ker]
    (χ : A →+ T) : Finite χ.range :=
  finite_range_of_torsion_values d χ fun a ↦ isAddTorsion_rationalCircle (χ a)

end ProCGroups.Abelian
