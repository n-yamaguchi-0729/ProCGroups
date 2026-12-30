/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerExtensions

/-!
# The canonical module over the profinite integers

Pointwise continuous additive extensions of the integral orbits suffice
to construct a module structure. Density gives the distributivity and
associativity axioms, as well as uniqueness.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion

namespace IntegerAction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

/-- The continuous extension of a scalar orbit. -/
def Extends.orbit (h : Extends M) (x : M) : ProfiniteInteger →ₜ+ M :=
  (h x).choose

/-- Integral scalars act by ordinary integer multiples. -/
theorem Extends.orbit_int (h : Extends M) (x : M) (n : ℤ) : h.orbit x n = n • x :=
  (h x).choose_spec n

/-- The unit acts identically. -/
theorem Extends.orbit_one (h : Extends M) (x : M) : h.orbit x 1 = x := by
  simpa only [Int.cast_one, one_zsmul] using h.orbit_int x 1

variable [T2Space M]

/-- The product of profinite integers acts by the composite. -/
theorem Extends.orbit_mul (h : Extends M) (a b : ProfiniteInteger) (x : M) :
    h.orbit x (a * b) = h.orbit (h.orbit x b) a := by
  refine congrFun (denseRange_cast.equalizer
    ((h.orbit x).continuous.comp
      (continuous_id.mul (continuous_const (y := b))))
    (h.orbit (h.orbit x b)).continuous ?_) a
  funext n
  change h.orbit x ((n : ProfiniteInteger) * b) = h.orbit (h.orbit x b) n
  rw [← zsmul_eq_mul, map_zsmul, h.orbit_int]

/-- The orbit of zero is constant. -/
theorem Extends.orbit_zero (h : Extends M) (a : ProfiniteInteger) : h.orbit 0 a = 0 := by
  refine congrFun (denseRange_cast.equalizer (h.orbit 0).continuous continuous_const ?_) a
  funext n
  exact (h.orbit_int 0 n).trans (smul_zero n)

variable [IsTopologicalAddGroup M]

/-- The action is additive in the module variable. -/
theorem Extends.orbit_add (h : Extends M) (a : ProfiniteInteger) (x y : M) :
    h.orbit (x + y) a = h.orbit x a + h.orbit y a := by
  refine congrFun (denseRange_cast.equalizer (h.orbit (x + y)).continuous
    ((h.orbit x).continuous.add (h.orbit y).continuous) ?_) a
  funext n
  change h.orbit (x + y) n = h.orbit x n + h.orbit y n
  rw [h.orbit_int, h.orbit_int, h.orbit_int, smul_add]

/-- The module structure constructed from the orbit extensions. -/
@[instance_reducible]
def Extends.module (h : Extends M) : Module ProfiniteInteger M where
  smul a x := h.orbit x a
  one_smul := h.orbit_one
  mul_smul := h.orbit_mul
  smul_zero := h.orbit_zero
  smul_add := h.orbit_add
  add_smul a b x := map_add (h.orbit x) a b
  zero_smul x := map_zero (h.orbit x)

omit [IsTopologicalAddGroup M] in
/-- The constructed action is the only one with continuous scalar orbits. -/
theorem Extends.smul_eq_orbit [Module ProfiniteInteger M] [ContinuousSMul ProfiniteInteger M]
    (h : Extends M) (a : ProfiniteInteger) (x : M) : a • x = h.orbit x a := by
  refine congrFun (denseRange_cast.equalizer (continuous_id.smul (continuous_const (y := x)))
    (h.orbit x).continuous ?_) a
  funext n
  exact (Int.cast_smul_eq_zsmul ProfiniteInteger n x).trans (h.orbit_int x n).symm

end IntegerAction

end CompletedGroupAlgebra
