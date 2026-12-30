/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.PrescribedLetters

/-!
# Strong lifting for free pro-class groups of infinite rank

A small base leaves enough letters to generate the whole kernel.
This works directly for arbitrary kernels, including infinite ones.
-/

@[expose] public section

namespace ProCGroups.Generation

open LocalWeight
open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- An infinite upper bound for local weight also bounds the size
of a minimal converging generating set. -/
theorem convergentGeneratorRank_le_of_localWeight_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hw : localWeight G ≤ κ) : convergentGeneratorRank G ≤ some κ := by
  obtain ⟨Y, _, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  rw [he, Option.some_le_some]
  rcases le_total ℵ₀ (#Y) with hi | hi
  · exact (convergentGeneratorRank_eq_localWeight he hi).le.trans hw
  · exact hi.trans hκ

end ProCGroups.Generation

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open Characterization LocalWeight
open scoped Cardinal

include hι

/-- A free pro-`C` group on an infinite converging basis has the
strong lifting property over pro-`C` groups. -/
theorem hasStrongLiftingProperty [Infinite X] (hC : C.Formation) :
    HasStrongLiftingProperty F (.proC C) := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb ha
  rcases subsingleton_or_nontrivial F with ht | ht
  · rw [localWeight_of_finite (G := F)] at hb
    exact ((one_le_localWeight B).not_gt hb).elim
  rw [← hι.mk_eq_localWeight hC] at hb ha
  have : CompactSpace α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker α).isClosedEmbedding_subtypeVal.compactSpace
  exact hι.hasProperLifts_of_kernel_rank he.1 α hα hb
    (convergentGeneratorRank_le_of_localWeight_le (Cardinal.aleph0_le_mk X)
      ((localWeight_subgroup_le _).trans ha))

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
