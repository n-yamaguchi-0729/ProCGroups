/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.IndependentSolutions
public import Nyll.ProCGroups.FreeProC.Multiplicity.UpperBound

/-!
# Exact counts for nontrivial finite embedding problems
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

/-- Every nontrivial finite `C`-embedding problem has exactly `κ`
proper solutions, without requiring a splitting of the cover. -/
def HasExactFiniteSolutionCount (C : FiniteGroupClass.{u}) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (κ : Cardinal.{u}) : Prop :=
  ∀ P : TopologicalEmbeddingProblem G, IsFiniteCEmbeddingProblem C P →
    P.IsNontrivial → #P.ProperSolution = κ

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A free group of infinite rank has the indicated lower bound for
every nontrivial problem satisfying the strong lifting bounds. -/
theorem IsFreeOfRank.many_solutions (h : IsFreeOfRank C G κ) (hκ : ℵ₀ ≤ κ)
    (P : TopologicalEmbeddingProblem G) (hp : P.InClass (.proC C)) (hn : P.IsNontrivial)
    (hb : localWeight P.B < κ) (ha : localWeight P.A ≤ κ) :
    κ ≤ #P.ProperSolution := by
  obtain ⟨X, rfl, ι, hι⟩ := h
  have : Infinite X := Cardinal.aleph0_le_mk_iff.mp hκ
  obtain ⟨I, he, ψ, hi⟩ := hι.many_proper_solutions P hp hn hb ha
  exact he.ge.trans (Cardinal.mk_le_of_injective hi)

/-- For finite targets the lower bound equals the upper bound. -/
theorem IsFreeOfRank.exactFiniteSolutionCount [Infinite G] (h : IsFreeOfRank C G κ)
    (hC : C.Formation) (hκ : ℵ₀ ≤ κ) : HasExactFiniteSolutionCount C G κ := by
  intro P hp hn
  have hc := hp.inClass
  obtain ⟨_, _, _, _, _, _⟩ := hp
  have he := convergentGeneratorRank_eq_localWeight (h.rank_eq hC) hκ
  refine le_antisymm (P.mk_properSolution_le.trans_eq he.symm)
    (h.many_solutions hκ P hc hn ?_ ?_)
  · rw [localWeight_of_finite]
    exact Cardinal.one_lt_aleph0.trans_le hκ
  · rw [localWeight_of_finite]
    exact (Cardinal.one_lt_aleph0.trans_le hκ).le

/-- In particular every infinite free pro-`C` group of infinite rank
over a formation is quasifree of that rank. -/
theorem IsFreeOfRank.isQuasifreeOfRank [Infinite G] (h : IsFreeOfRank C G κ)
    (hC : C.Formation) (hκ : ℵ₀ ≤ κ) : IsQuasifreeOfRank C G κ :=
  ⟨h.proC, hκ, fun P hp ↦ h.exactFiniteSolutionCount hC hκ P hp.1⟩

end ProCGroups.FreeProC.Characterization
