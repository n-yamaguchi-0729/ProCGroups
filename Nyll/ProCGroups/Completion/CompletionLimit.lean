/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.QuotientLimit
public import Nyll.ProCGroups.Completion.UniversalProperty

/-!
# The quotient presentation for a completion of a topological group
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion.IsProCCompletion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : G →ₜ* F} (hι : IsProCCompletion C G F ι)

/-- Any pro-`C` completion has a canonical projection to every
continuous discrete quotient of its source in `C`. -/
def project (U : OpenNormalSubgroupInClass C G) :
    F →ₜ* G ⧸ (U.val : Subgroup G) :=
  letI := C.finite U.property
  hι.lift (HasOpenNormalBasisInClass.of_finite_discrete_mem U.property) U.quotientProj

/-- Projection agrees with the original quotient homomorphism. -/
@[simp]
theorem project_apply (U : OpenNormalSubgroupInClass C G) (x : G) :
    hι.project U (ι x) = U.quotientProj x := by
  have := C.finite U.property
  exact DFunLike.congr_fun (hι.lift_spec
    (HasOpenNormalBasisInClass.of_finite_discrete_mem U.property) U.quotientProj) x

/-- The completion is canonically isomorphic to the limit of its
source's continuous discrete quotients in the formation. -/
def equivInverseLimit :
    F ≃ₜ* (openNormalSubgroupInClassSystem C G).inverseLimit :=
  quotientConeEquiv hC hι.hasOpenNormalBasisInClass hι.denseRange hι.project hι.project_apply

/-- The isomorphism sends each source element to its residue classes. -/
theorem equivInverseLimit_projection (U : OpenNormalSubgroupInClass C G) (x : G) :
    (openNormalSubgroupInClassSystem C G).projection (OrderDual.toDual U)
      (hι.equivInverseLimit hC (ι x)) = U.quotientProj x := hι.project_apply U x

include hC in
/-- The completed group satisfies the topological group limit property. -/
theorem isGroupLimit :
    (openNormalSubgroupInClassSystem C G).IsGroupLimit
      (fun i ↦ hι.project (OrderDual.ofDual i)) :=
  quotientCone_isGroupLimit hC hι.hasOpenNormalBasisInClass hι.denseRange hι.project
    hι.project_apply

end ProCGroups.Completion.IsProCCompletion
