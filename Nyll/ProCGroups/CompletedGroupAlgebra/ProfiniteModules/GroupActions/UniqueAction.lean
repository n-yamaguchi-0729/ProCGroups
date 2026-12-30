/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.AlgebraAction

/-!
# Uniqueness of completed group algebra actions

A continuous action with the given coefficient action determines a
continuous linear orbit map for each vector. Density of the span of
the group elements then gives uniqueness of the extension.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]
variable {a b : Module (CompletedGroupAlgebraCarrier R G) M}

/-- An extended action supplies continuous linear orbit maps. -/
def IsContinuousExtension.linearOrbit (h : IsContinuousExtension R G M a) (x : M) :
    CompletedGroupAlgebraCarrier R G →L[R] M := by
  let _ := a
  have := h.tower
  have := h.1
  exact {
    toFun c := c • x
    map_add' c d := add_smul c d x
    map_smul' r c := smul_assoc r c x
    cont := continuous_id.smul continuous_const }

/-- Evaluation on a group element recovers the original action. -/
theorem IsContinuousExtension.linearOrbit_of (h : IsContinuousExtension R G M a) (x : M)
    (g : G) : h.linearOrbit x (completedGroupAlgebraOf R G g) = g • x :=
  h.2.2 g x

/-- Any continuous extension forces extendibility of each scalar orbit. -/
theorem IsContinuousExtension.hasExtendedOrbits (h : IsContinuousExtension R G M a) :
    HasExtendedOrbits R G M :=
  fun x ↦ ⟨h.linearOrbit x, h.linearOrbit_of x⟩

/-- Uniqueness only needs Hausdorff separation on the target module. -/
theorem IsContinuousExtension.unique [T2Space M] (ha : IsContinuousExtension R G M a)
    (hb : IsContinuousExtension R G M b) : a = b := by
  apply Module.ext
  funext c x
  have he : ha.linearOrbit x = hb.linearOrbit x :=
    completedGroupAlgebraContinuousLinearMap_ext_of_basis R G fun g ↦
      (ha.linearOrbit_of x g).trans (hb.linearOrbit_of x g).symm
  exact DFunLike.congr_fun he c

variable [IsTopologicalAddGroup M] [T2Space M] [ContinuousConstSMul G M] [SMulCommClass G R M]

/-- The given action is exactly the one constructed from the extended
orbits. -/
theorem HasExtendedOrbits.eq_module (h : HasExtendedOrbits R G M)
    (ha : IsContinuousExtension R G M a) : a = h.module := by
  apply Module.ext
  funext c x
  exact DFunLike.congr_fun (h.unique x (ha.linearOrbit x) (ha.linearOrbit_of x)) c

/-- A jointly continuous extension of the scalar orbits yields a unique
continuous module structure. -/
theorem HasExtendedOrbits.existsUnique (h : HasExtendedOrbits R G M)
    (hc : letI := h.module; ContinuousSMul (CompletedGroupAlgebraCarrier R G) M) :
    ∃! a : Module (CompletedGroupAlgebraCarrier R G) M, IsContinuousExtension R G M a :=
  ⟨h.module, h.extends_of_continuous hc, fun _ ha ↦ h.eq_module ha⟩

end GroupAction

end CompletedGroupAlgebra
