/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.ExtendedOrbits

/-!
# Identities for extended scalar orbits

Density promotes the action law for group elements to the corresponding
identities on completed scalars. The first step handles multiplication
on the left by a group element, the second arbitrary multiplication.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

namespace HasExtendedOrbits

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]
variable (h : HasExtendedOrbits R G M)

/-- The unit acts as the identity. -/
theorem orbit_one (x : M) : h.orbit x 1 = x := by
  rw [← completedGroupAlgebraOf_one R G, h.orbit_of, one_smul]

/-- The orbit extension respects the coefficient action. -/
theorem orbit_algebraMap (r : R) (x : M) :
    h.orbit x (algebraMap R (CompletedGroupAlgebraCarrier R G) r) = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.orbit_one]

variable [T2Space M]

/-- The extension is additive in the module element. -/
theorem orbit_add [IsTopologicalAddGroup M] (x y : M) :
    h.orbit (x + y) = h.orbit x + h.orbit y := by
  apply completedGroupAlgebraContinuousLinearMap_ext_of_basis R G
  intro g
  rw [add_apply, h.orbit_of, h.orbit_of, h.orbit_of, smul_add]

/-- The zero element has constant zero orbit. -/
theorem orbit_zero : h.orbit 0 = 0 := by
  apply completedGroupAlgebraContinuousLinearMap_ext_of_basis R G
  intro g
  rw [h.orbit_of, smul_zero]
  rfl

variable [ContinuousConstSMul G M] [SMulCommClass G R M]

/-- Left multiplication by a group element implements the given action. -/
theorem orbit_of_mul (g : G) (b : CompletedGroupAlgebraCarrier R G) (x : M) :
    h.orbit x (completedGroupAlgebraOf R G g * b) = g • h.orbit x b := by
  apply completedGroupAlgebra_induction_closed R G
    (fun a ↦ h.orbit x (completedGroupAlgebraOf R G g * a) = g • h.orbit x a)
  · exact isClosed_eq ((h.orbit x).continuous.comp (continuous_const.mul continuous_id))
      ((h.orbit x).continuous.const_smul g)
  · intro k
    rw [← completedGroupAlgebraOf_mul, h.orbit_of, h.orbit_of, mul_smul]
  · rw [mul_zero, map_zero, smul_zero]
  · intro a b ha hb
    rw [mul_add, map_add, ha, hb, map_add, smul_add]
  · intro r a ha
    rw [mul_smul_comm, map_smul, ha, map_smul, smul_comm g r]

/-- Multiplication in the completed group algebra acts by composition. -/
theorem orbit_mul (a b : CompletedGroupAlgebraCarrier R G) (x : M) :
    h.orbit x (a * b) = h.orbit (h.orbit x b) a := by
  apply completedGroupAlgebra_induction_closed R G
    (fun c ↦ h.orbit x (c * b) = h.orbit (h.orbit x b) c)
  · exact isClosed_eq ((h.orbit x).continuous.comp (continuous_id.mul continuous_const))
      (h.orbit _).continuous
  · intro g
    rw [h.orbit_of_mul, h.orbit_of]
  · rw [zero_mul, map_zero, map_zero]
  · intro c d hc hd
    rw [add_mul, map_add, hc, hd, map_add]
  · intro r c hc
    rw [smul_mul_assoc, map_smul, hc, map_smul]

end HasExtendedOrbits

end GroupAction

end CompletedGroupAlgebra
