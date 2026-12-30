/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.UniqueAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.OrbitContinuity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactModuleSeparation

/-!
# Continuous modules for the completed group algebra

Commuting continuous actions extend uniquely on the discrete and
profinite module categories (Ribes–Zalesskii, Proposition 5.3.6(d)).
For more general Hausdorff topological modules one can characterize
existence by the extension and continuity of the scalar orbits.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]
variable [SMulCommClass G R M]

/-- An exact criterion for extension on a Hausdorff topological module. -/
theorem existsUnique_iff_orbit_extension [T2Space M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul G M] :
    (∃! a : Module (CompletedGroupAlgebraCarrier R G) M, IsContinuousExtension R G M a) ↔
      ∃ h : HasExtendedOrbits R G M,
        letI := h.module
        ContinuousSMul (CompletedGroupAlgebraCarrier R G) M := by
  constructor
  · rintro ⟨a, ha, _⟩
    refine ⟨ha.hasExtendedOrbits, ?_⟩
    have hc := ha.1
    rw [ha.hasExtendedOrbits.eq_module ha] at hc
    exact hc
  · rintro ⟨h, hc⟩
    exact h.existsUnique hc

variable [ContinuousSMul G M] [ContinuousSMul R M]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- On a discrete module the commuting actions extend in exactly one way. -/
theorem existsUnique_discrete [DiscreteTopology M] :
    ∃! a : Module (CompletedGroupAlgebraCarrier R G) M, IsContinuousExtension R G M a :=
  (hasExtendedOrbits_discrete R G M).existsUnique
    (hasExtendedOrbits_discrete R G M).continuous_discrete

variable [T2Space G] [CompactSpace R] [T2Space R] [IsTopologicalAddGroup M]
  [CompactSpace M] [T2Space M]

/-- On a compact Hausdorff module the commuting actions extend in exactly
one way. This includes all profinite modules. -/
theorem existsUnique_profinite :
    ∃! a : Module (CompletedGroupAlgebraCarrier R G) M, IsContinuousExtension R G M a := by
  have := compactRing_totallyDisconnectedSpace R
  have := compactModule_totallyDisconnectedSpace R (M := M)
  exact (hasExtendedOrbits_profinite R G M).existsUnique
    (hasExtendedOrbits_profinite R G M).continuous_profinite

end GroupAction

end CompletedGroupAlgebra
