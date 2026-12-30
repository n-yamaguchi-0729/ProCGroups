/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.OrbitIdentities
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.Restriction

/-!
# Extending commuting actions to the completed algebra

Linear extension of every group orbit gives a module structure.
Its restrictions realize the given coefficient and group actions.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]

variable (R G M) in
/-- A continuous module structure extending both given actions. -/
def IsContinuousExtension (a : Module (CompletedGroupAlgebraCarrier R G) M) : Prop :=
  (letI := a; ContinuousSMul (CompletedGroupAlgebraCarrier R G) M) ∧
  (∀ r : R, ∀ x : M, a.smul (algebraMap R (CompletedGroupAlgebraCarrier R G) r) x = r • x) ∧
    ∀ g : G, ∀ x : M, a.smul (completedGroupAlgebraOf R G g) x = g • x

/-- Such an extension has the expected scalar tower. -/
theorem IsContinuousExtension.tower {a : Module (CompletedGroupAlgebraCarrier R G) M}
    (h : IsContinuousExtension R G M a) :
    letI := a
    IsScalarTower R (CompletedGroupAlgebraCarrier R G) M := by
  let _ := a
  exact IsScalarTower.of_algebraMap_smul h.2.1

/-- Such an extension recovers the given group action by restriction. -/
theorem IsContinuousExtension.restrict_eq {a : Module (CompletedGroupAlgebraCarrier R G) M}
    (h : IsContinuousExtension R G M a) :
    letI := a
    restrict R G M = ‹DistribMulAction G M› := by
  let _ := a
  exact DistribMulAction.ext (funext fun g ↦ funext (h.2.2 g))

/-- Such an extension recovers the given coefficient action by restriction. -/
theorem IsContinuousExtension.restrictCoeff_eq {a : Module (CompletedGroupAlgebraCarrier R G) M}
    (h : IsContinuousExtension R G M a) :
    letI := a
    restrictCoeff R G M = ‹Module R M› := by
  let _ := a
  exact Module.ext (funext fun r ↦ funext (h.2.1 r))

namespace HasExtendedOrbits

variable [IsTopologicalAddGroup M] [T2Space M] [ContinuousConstSMul G M] [SMulCommClass G R M]
variable (h : HasExtendedOrbits R G M)

/-- The module structure on a space with commuting actions, obtained by
extending the scalar orbits. -/
@[instance_reducible]
def module : Module (CompletedGroupAlgebraCarrier R G) M where
  smul a x := h.orbit x a
  one_smul := h.orbit_one
  mul_smul := h.orbit_mul
  smul_zero a := DFunLike.congr_fun h.orbit_zero a
  smul_add a x y := DFunLike.congr_fun (h.orbit_add x y) a
  add_smul a b x := map_add (h.orbit x) a b
  zero_smul x := map_zero (h.orbit x)

/-- Continuity of the constructed action suffices for the full extension
property. -/
theorem extends_of_continuous
    (hc : letI := h.module; ContinuousSMul (CompletedGroupAlgebraCarrier R G) M) :
    IsContinuousExtension R G M h.module :=
  ⟨hc, h.orbit_algebraMap, fun g x ↦ h.orbit_of x g⟩

end HasExtendedOrbits

end GroupAction

end CompletedGroupAlgebra
