/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.ConvergingBasis
public import Nyll.ProCGroups.FreeProC.Pointed.SpaceBasis

/-!
# Rank of a free group on an unpointed profinite space
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnSpace C ι)

open Characterization LocalWeight
open scoped Cardinal

include hι

/-- In the finite discrete case the original generators are a
converging basis. -/
theorem converging_of_discrete [DiscreteTopology X] [Finite X] :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι := by
  obtain ⟨hf, _, hg, h⟩ := freeOnSpace_iff.mp hι
  exact ⟨hf, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _, hg,
    fun ha f _ ↦ h ha f continuous_of_discreteTopology⟩

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Infinite X]

/-- Weight for an infinite unpointed profinite space of generators. -/
theorem localWeight_eq_rho [Nontrivial F] (hC : C.Formation) :
    localWeight F = rho X := by
  have he := (hι.embedding_and_ne_one hC).1
  exact (localWeight_eq_rho_of_closedGeneratingSet F (Set.range ι) he.isClosed_range
    (freeOnSpace_iff.mp hι).2.2.1 (Set.infinite_range_of_injective he.injective)).trans
      (rho_eq_of_homeomorph _ _ he.isEmbedding.toHomeomorph.symm)

/-- The unpointed free group on an infinite profinite space has a
converging basis of cardinality equal to its clopen cardinal. -/
theorem isFreeOfRank_rho (hC : C.Formation) : IsFreeOfRank C F (rho X) := by
  unfold IsEpimorphicallyFreeProCGroupOnSpace at hι
  rcases subsingleton_or_nontrivial F with ht | ht
  · apply IsFreeOfRank.of_trivial_class hι.hasOpenNormalBasisInClass
    intro A _ ha
    rcases subsingleton_or_nontrivial A with h | h
    · exact h
    · have := hι.nontrivial_of_infinite hC ha
      exact (not_subsingleton F ht).elim
  exact HasStrongLiftingProperty.isFreeOfRank hC hι.hasOpenNormalBasisInClass
    (hι.hasStrongLiftingProperty hC) (localWeight_eq_rho hι hC).symm (aleph0_le_rho X)

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
