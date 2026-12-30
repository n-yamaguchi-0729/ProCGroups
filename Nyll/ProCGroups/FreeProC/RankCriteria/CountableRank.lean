/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteRank
public import Nyll.ProCGroups.FreeProC.Lifting.FiniteClassTest

/-!
# Countably infinite rank freeness via finite embedding problems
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
    (hC : C.Formation) (hG : HasOpenNormalBasisInClass C G)

include hC hG

/-- In the infinite local weight case one may test directly for
freeness of rank equal to the weight. -/
theorem isFreeOfRank_iff_of_infinite_weight (hw : κ = localWeight G) (hκ : ℵ₀ ≤ κ) :
    IsFreeOfRank C G κ ↔ HasStrongLiftingProperty G (.proC C) :=
  ⟨fun h ↦ h.hasStrongLiftingProperty hC hκ, fun h ↦ h.isFreeOfRank hC hG hw hκ⟩

/-- **Ribes–Zalesskii, Corollary 3.5.10.** A pro-`C` group of countably
infinite local weight is free of countably infinite rank if and only
if every finite `C`-embedding problem has a proper solution. -/
theorem isFreeOfRank_aleph0_iff (hw : localWeight G = ℵ₀) :
    IsFreeOfRank C G ℵ₀ ↔
      ∀ P : TopologicalEmbeddingProblem G, IsFiniteCEmbeddingProblem C P →
        Nonempty P.ProperSolution :=
  (isFreeOfRank_iff_of_infinite_weight hC hG hw.symm le_rfl).trans
    (hasStrongLiftingProperty_proC_iff_finite hC hw)

/-- Under the same hypotheses the free basis can be indexed by any
prescribed countably infinite set. -/
theorem exists_countable_basis_iff (hw : localWeight G = ℵ₀)
    (X : Type u) [Countable X] [Infinite X] :
    (∃ ι : X → G, IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X G ι) ↔
      ∀ P : TopologicalEmbeddingProblem G, IsFiniteCEmbeddingProblem C P →
        Nonempty P.ProperSolution := by
  have he := le_antisymm (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable X))
    (Cardinal.aleph0_le_mk X)
  rw [← isFreeOfRank_aleph0_iff hC hG hw]
  exact ⟨fun h ↦ ⟨X, he, h⟩, fun h ↦ h.exists_basis he⟩

end ProCGroups.FreeProC.Characterization
