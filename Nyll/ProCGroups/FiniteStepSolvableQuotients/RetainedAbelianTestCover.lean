/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianCovers

/-!
# The abelian covers needed for intrinsic cusp tests

Every open subgroup of the original abelianization has an actual open preimage in the
metabelian group. Its preimage in the original group contains the first derived subgroup, so
the existing retained-cover theorem applies. A transported roots map factors through this
cover whenever its abelian closed cyclic image has its chosen generator in the specified
open subgroup.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual metabelian cover corresponding to an open abelian subgroup. -/
def metabelianCoverOfAbelianOpen (V : OpenSubgroup (TopologicalAbelianization G)) :
    OpenSubgroup (MaxSolvQuot G 2) :=
  preimageOpenSubgroup (metabelianAbelianProjection G) V

/-- The original cover is abelian over the base; the derived containment is proved. -/
theorem metabelianCoverOfAbelianOpen_contains_first_derived
    (V : OpenSubgroup (TopologicalAbelianization G)) :
    topDerivedTop G 1 ≤
      (metabelianCoverOfAbelianOpen G V : Subgroup (MaxSolvQuot G 2)).comap
        (toMaxSolvQuot G 2) := by
  intro x hx
  change TopologicalAbelianization.mk G x ∈ V
  rw [TopologicalAbelianization.mk_eq_one_iff.mpr hx]
  exact V.one_mem

/-- The retained cover projects to the specified open abelian subgroup. -/
def metabelianAbelianTestProjection (V : OpenSubgroup (TopologicalAbelianization G)) :
    (metabelianCoverOfAbelianOpen G V : Subgroup (MaxSolvQuot G 2)) →ₜ*
      (V : Subgroup (TopologicalAbelianization G)) :=
  ContinuousMonoidHom.restrictPreimage (metabelianAbelianProjection G)
    (V : Subgroup (TopologicalAbelianization G))

/-- All elements of the specified open abelian subgroup occur in its actual cover. -/
theorem metabelianAbelianTestProjection_surjective
    (V : OpenSubgroup (TopologicalAbelianization G)) :
    Function.Surjective (metabelianAbelianTestProjection G V) :=
  ContinuousMonoidHom.restrictPreimage_surjective (metabelianAbelianProjection G)
    (metabelianAbelianProjection_surjective G) (V : Subgroup (TopologicalAbelianization G))

/-- The original transported roots map factors into every required abelian
cover; the factor is obtained by restriction, with no full-group lift. -/
theorem rootsMap_factors_through_metabelianAbelianTest
    {R : Type v} [Group R] (psi : R →* MaxSolvQuot G 2)
    (z : TopologicalAbelianization G)
    (hgen : (Subgroup.zpowers z).topologicalClosure =
      ((metabelianAbelianProjection G).toMonoidHom.comp psi).range)
    (V : OpenSubgroup (TopologicalAbelianization G)) (hzV : z ∈ V) :
    ∃ psiV : R →* (metabelianCoverOfAbelianOpen G V : Subgroup (MaxSolvQuot G 2)),
      (metabelianCoverOfAbelianOpen G V : Subgroup (MaxSolvQuot G 2)).subtype.comp psiV =
        psi := by
  have hle : ((metabelianAbelianProjection G).toMonoidHom.comp psi).range ≤
      (V : Subgroup (TopologicalAbelianization G)) := by
    rw [← hgen]
    exact (Subgroup.zpowers z).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr hzV) V.isClosed
  refine ⟨psi.codRestrict
    (metabelianCoverOfAbelianOpen G V : Subgroup (MaxSolvQuot G 2)) ?_, rfl⟩
  intro t
  exact hle ⟨t, rfl⟩

end ProCGroups.FiniteStepSolvableQuotients
