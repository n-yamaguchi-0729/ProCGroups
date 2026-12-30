/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteBasis

/-!
# Finite lifting without a finiteness assumption on the basis
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A free group has proper lifts through a finite cover whenever the
size of its chosen basis suffices to generate the covering group. -/
theorem IsFreeOfRank.hasProperLifts_of_finite (h : IsFreeOfRank C G κ)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Finite A] [DiscreteTopology A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Finite B] [DiscreteTopology B]
    (ha : HasOpenNormalBasisInClass C A)
    (α : A →ₜ* B) (hα : Function.Surjective α) (hr : topologicalRank A ≤ κ) :
    HasProperLifts G α := by
  obtain ⟨X, rfl, ι, hι⟩ := h
  rcases finite_or_infinite X with ht | ht
  · apply hι.hasProperLifts_of_finite_basis ha α hα
    rwa [convergentGeneratorRank_of_finitelyGenerated topologicallyFinitelyGenerated_of_finite,
      Option.some_le_some]
  apply hι.hasProperLifts_of_kernel_rank ha α hα
  · rw [localWeight_of_finite]
    exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk X)
  · have hf : TopologicallyFinitelyGenerated α.toMonoidHom.ker :=
      topologicallyFinitelyGenerated_of_finite
    rw [convergentGeneratorRank_of_finitelyGenerated hf, Option.some_le_some]
    exact (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hf).le.trans
      (Cardinal.aleph0_le_mk X)

/-- A lower bound on the number of generators of the free source
also suffices. -/
theorem IsFreeOfRank.topologicalRank_le (h : IsFreeOfRank C G κ) :
    topologicalRank G ≤ κ := by
  obtain ⟨X, rfl, ι, hι⟩ := h
  exact (topologicalRank_le_mk_of_topologicallyGenerates hι.generates_range).trans
    Cardinal.mk_range_le

end ProCGroups.FreeProC.Characterization
