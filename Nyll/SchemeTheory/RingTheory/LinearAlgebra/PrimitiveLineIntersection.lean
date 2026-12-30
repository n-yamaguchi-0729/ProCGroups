/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs

/-!
# Nontrivial intersection of primitive rank-one submodules

A coordinate functional taking value one witnesses primitivity. Two such lines in a
torsion-free module which meet nontrivially differ by a unit. The argument needs neither a
saturation API nor a field of fractions.
-/

@[expose] public section

namespace AnabelianGeometry.CuspidalInertia

variable {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M]

/-- Split primitive vectors with a common nonzero multiple differ by a unit. -/
theorem exists_unit_smul_of_nonzero_intersection_of_retractions
    (x y : M) (fx fy : M →ₗ[R] R) (hx : fx x = 1) (hy : fy y = 1)
    (a b : R) (hab : a • x = b • y) (hne : a • x ≠ 0) :
    ∃ u : Rˣ, y = (u : R) • x := by
  have hb : b ≠ 0 := by
    intro h
    exact hne (hab.trans (by rw [h, zero_smul]))
  have ha' : a = b * fx y := by
    have h := congrArg fx hab
    simpa only [map_smul, smul_eq_mul, hx, mul_one] using h
  have hb' : b = a * fy x := by
    have h := congrArg fy hab
    simpa only [map_smul, smul_eq_mul, hy, mul_one] using h.symm
  have hu : fx y * fy x = 1 := by
    apply mul_left_cancel₀ hb
    calc
      b * (fx y * fy x) = (b * fx y) * fy x := (mul_assoc _ _ _).symm
      _ = a * fy x := congrArg (fun z => z * fy x) ha'.symm
      _ = b := hb'.symm
      _ = b * 1 := (mul_one b).symm
  let u : Rˣ :=
    { val := fx y
      inv := fy x
      val_inv := hu
      inv_val := (mul_comm _ _).trans hu }
  refine ⟨u, ?_⟩
  have he : b • ((u : R) • x - y) = 0 := by
    rw [smul_sub, smul_smul]
    change (b * fx y) • x - b • y = 0
    rw [← ha', hab, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hb)).symm

/-- Nontrivially intersecting split primitive lines are the same submodule. -/
theorem primitive_span_eq_of_nonzero_intersection
    (x y : M) (fx fy : M →ₗ[R] R) (hx : fx x = 1) (hy : fy y = 1)
    (z : M) (hzx : z ∈ Submodule.span R {x}) (hzy : z ∈ Submodule.span R {y})
    (hz : z ≠ 0) : Submodule.span R {x} = Submodule.span R {y} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzx
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hzy
  obtain ⟨u, hu⟩ := exists_unit_smul_of_nonzero_intersection_of_retractions
    x y fx fy hx hy a b (ha.trans hb.symm) (fun h => hz (ha.symm.trans h))
  rw [hu, Submodule.span_singleton_smul_eq u.isUnit]

end AnabelianGeometry.CuspidalInertia
