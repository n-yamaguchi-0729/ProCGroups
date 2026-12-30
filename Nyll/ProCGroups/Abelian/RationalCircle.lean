/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# The discrete rational circle in the unit circle

The ordinary quotient topology on the rational circle does not play a
role in Pontryagin duality for profinite groups. We give the groups of
finite-order values their discrete topology, reserving the original
topology of the circle for continuous circle-valued characters.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality

/-- The group `ℚ/ℤ`, written multiplicatively and equipped with the discrete topology. -/
def RationalCircle := Multiplicative (AddCircle (1 : ℚ))
  deriving CommGroup

instance : TopologicalSpace RationalCircle := ⊥

instance : DiscreteTopology RationalCircle := ⟨rfl⟩

/-- Inclusion of the rational circle into the real circle by change of scalars. -/
def rationalToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      apply AddSubgroup.zmultiples_le.mpr
      change ((1 : ℚ) : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ)
      rw [Rat.cast_one]
      exact AddSubgroup.mem_zmultiples _)

/-- On rational representatives the inclusion is the usual cast. -/
theorem rationalToReal_coe (q : ℚ) :
    rationalToReal q = ((q : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Two rational numbers differing by a real integer already agree modulo `ℤ`. -/
theorem rationalToReal_injective : Function.Injective rationalToReal := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hx
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n, ?_⟩
  apply (Rat.cast_injective (α := ℝ))
  rw [zsmul_one, Rat.cast_intCast]
  rwa [zsmul_one] at hn

/-- The character `q ↦ exp(2πiq)` identifies the rational circle with all
finite-order values on the unit circle. -/
def rationalInclusion : RationalCircle →ₜ* Circle where
  toFun x := (rationalToReal (Multiplicative.toAdd x)).toCircle
  map_one' := by
    change (rationalToReal 0).toCircle = 1
    rw [map_zero, AddCircle.toCircle_zero]
  map_mul' x y := by
    change (rationalToReal (Multiplicative.toAdd x + Multiplicative.toAdd y)).toCircle = _
    rw [map_add, AddCircle.toCircle_add]
  continuous_toFun := continuous_of_discreteTopology

/-- The rational inclusion is injective. -/
theorem rationalInclusion_injective : Function.Injective rationalInclusion := by
  intro x y h
  exact congrArg Multiplicative.ofAdd (rationalToReal_injective
    (AddCircle.injective_toCircle one_ne_zero h))

/-- The image of `ℚ/ℤ` consists exactly of the torsion of the circle. -/
theorem mem_range_rationalInclusion_iff {z : Circle} :
    z ∈ rationalInclusion.toMonoidHom.range ↔ IsOfFinOrder z := by
  have ht (x : AddCircle (1 : ℝ)) : IsOfFinOrder x.toCircle ↔ IsOfFinAddOrder x := by
    rw [isOfFinOrder_iff_pow_eq_one, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [← AddCircle.toCircle_nsmul, ← AddCircle.toCircle_zero (T := 1),
      (AddCircle.injective_toCircle one_ne_zero).eq_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))
      (Multiplicative.toAdd x)
    apply (ht (rationalToReal (Multiplicative.toAdd x))).mpr
    rw [← hq]
    change IsOfFinAddOrder ((q : ℝ) : AddCircle (1 : ℝ))
    exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q, (div_one _).symm⟩
  · obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
    rw [AddCircle.homeomorphCircle_apply] at ha
    rw [← ha, ht]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
    intro h
    obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h
    rw [div_one] at hq
    exact ⟨Multiplicative.ofAdd (q : AddCircle (1 : ℚ)), by
      change AddCircle.toCircle (T := 1) (q : ℝ) = AddCircle.toCircle (T := 1) x
      rw [hq]⟩

end ProCGroups.Duality
