/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.LiftingDiagrams

/-!
# Restriction of projective profinite modules to closed subgroups

Ribes–Zalesskii, Corollary 5.7.2(b). Use the finite lifting
criterion for profinite projectives. Coinduction of a finite
subgroup-module diagram may have infinite modules, but they are
discrete, and ambient projectives lift against every discrete
surjection. There is no index assumption on the closed subgroup.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open SubgroupAction

universe w z

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [T2Space R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {P : Type*} [AddCommGroup P] [TopologicalSpace P] [CompactSpace P]
  [Module (CompletedGroupAlgebraCarrier R G) P]
  [ContinuousSMul (CompletedGroupAlgebraCarrier R G) P]

/-- The restriction of a profinite projective solves every finite lifting problem. -/
theorem ProfiniteProjective.finiteLifting_subgroup
    (hP : ProfiniteProjective.{w} (CompletedGroupAlgebraCarrier R G) P)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    let _ := restriction R H P
    FiniteLifting.{z} (CompletedGroupAlgebraCarrier R H) P := by
  let _ := restriction R H P
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Coinduced.discrete_lifting hH hP

/-- Restricting scalars from the ambient completed group algebra to that
of a closed subgroup preserves profinite projectivity. -/
theorem ProfiniteProjective.restrict_closedSubgroup [IsTopologicalAddGroup P]
    [TotallyDisconnectedSpace P]
    (hP : ProfiniteProjective.{w} (CompletedGroupAlgebraCarrier R G) P)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    let _ := restriction R H P
    ProfiniteProjective.{z} (CompletedGroupAlgebraCarrier R H) P := by
  let _ := restriction R H P
  have := continuous_restriction R H P
  let : CompactSpace (CompletedGroupAlgebraCarrier R H) :=
    completedGroupAlgebra_compactSpace H R
  exact (hP.finiteLifting_subgroup H hH :
    FiniteLifting.{w} (CompletedGroupAlgebraCarrier R H) P).projective

end CompletedGroupAlgebra
