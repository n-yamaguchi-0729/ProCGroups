/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.StrongLifting
public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteRank

/-!
# Freeness characterized by the number of solutions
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

/-- At the local weight the lower bound by a family of distinct
proper solutions already implies the exact cardinality. -/
theorem exactFiniteSolutionCount_iff_atLeast [Infinite G] (hw : κ = localWeight G) :
    HasExactFiniteSolutionCount C G κ ↔
      ∀ P : TopologicalEmbeddingProblem G, IsFiniteCEmbeddingProblem C P →
        P.IsNontrivial → P.HasAtLeastProperSolutions κ := by
  refine ⟨fun h P hp hn ↦ ⟨_, h P hp hn, id, Function.injective_id⟩, ?_⟩
  intro h P hp hn
  obtain ⟨I, hi, ψ, hψ⟩ := h P hp hn
  obtain ⟨_, _, _, _, _, _⟩ := hp
  exact le_antisymm (P.mk_properSolution_le.trans_eq hw.symm)
    (hi.ge.trans (Cardinal.mk_le_of_injective hψ))

variable (hC : C.Formation) (hG : HasOpenNormalBasisInClass C G)

include hC hG

/-- The local weight suffices to state the criterion for
infinite rank. -/
theorem isFreeOfRank_iff_solutionCount_of_weight (hw : κ = localWeight G) (hκ : ℵ₀ ≤ κ) :
    IsFreeOfRank C G κ ↔ HasExactFiniteSolutionCount C G κ := by
  have : Infinite G := by
    refine ⟨fun hf ↦ ?_⟩
    rw [localWeight_of_finite] at hw
    exact (Cardinal.one_lt_aleph0.trans_le hκ).ne hw.symm
  exact ⟨fun h ↦ h.exactFiniteSolutionCount hC hκ,
    fun h ↦ HasStrongLiftingProperty.isFreeOfRank hC hG
      (h.hasStrongLiftingProperty hC hκ hw.ge) hw hκ⟩

/-- **Ribes–Zalesskii, Proposition 3.5.11**, with the necessary
nontrivial-kernel condition. A pro-`C` group of infinite rank `κ`
is free of rank `κ` if and only if every nontrivial finite
`C`-embedding problem has exactly `κ` proper solutions. -/
theorem isFreeOfRank_iff_solutionCount (hr : convergentGeneratorRank G = some κ) (hκ : ℵ₀ ≤ κ) :
    IsFreeOfRank C G κ ↔ HasExactFiniteSolutionCount C G κ :=
  isFreeOfRank_iff_solutionCount_of_weight hC hG (convergentGeneratorRank_eq_localWeight hr hκ) hκ

end ProCGroups.FreeProC.Characterization
