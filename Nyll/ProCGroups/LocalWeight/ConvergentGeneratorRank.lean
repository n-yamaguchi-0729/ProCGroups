/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.GeneratingSetsConvergingToOne
public import Nyll.ProCGroups.Abelian.OpenCharacterKernel

/-!
# Convergent generator rank and local weight

Ribes–Zalesskii, Definition 2.4.5 and Corollary 2.6.3. The optional rank
used in NYLL is always attained for profinite groups. It agrees with
ordinary topological rank for finitely generated groups and with local
weight otherwise.
-/

@[expose] public section

namespace ProCGroups

open Generation LocalWeight FiniteGeneration
open scoped Cardinal

universe u

namespace Generation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A generating set converging to one bounds the convergent generator rank. -/
theorem convergentGeneratorRank_le_mk {κ : Cardinal.{u}} {X : Set G}
    (hr : convergentGeneratorRank G = some κ) (hx : GeneratesAndConvergesToOne X) :
    κ ≤ #X := by
  rw [convergentGeneratorRank, dite_eq_left (show ∃ Y, GeneratesAndConvergesToOne (G := G) Y
    from ⟨X, hx⟩), Option.some_inj] at hr
  exact hr.ge.trans (csInf_le' ⟨X, hx, rfl⟩)

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The least cardinality of a convergent generating set of a profinite
group is attained by such a set. -/
theorem exists_generators_convergentGeneratorRank :
    ∃ X : Set G, GeneratesAndConvergesToOne X ∧ convergentGeneratorRank G = some (#X) := by
  have : NonarchimedeanGroup G := Duality.nonarchimedean_of_profinite
  obtain ⟨X, hX, hx⟩ := exists_generatorsConvergingToOne (G := G)
  have hg : GeneratesAndConvergesToOne X := ⟨hX, hx.to_convergesToOne⟩
  let C : Set Cardinal.{u} := {κ | ∃ Y : Set G, GeneratesAndConvergesToOne Y ∧ #Y = κ}
  obtain ⟨Y, hy, he⟩ := csInf_mem (show C.Nonempty from ⟨#X, X, hg, rfl⟩)
  refine ⟨Y, hy, ?_⟩
  rw [convergentGeneratorRank, dite_eq_left (show ∃ Z, GeneratesAndConvergesToOne (G := G) Z
    from ⟨X, hg⟩), he]

/-- **Ribes–Zalesskii, Corollary 2.6.3.** If the convergent generator rank
is infinite, it equals local weight. -/
theorem convergentGeneratorRank_eq_localWeight {κ : Cardinal.{u}}
    (hr : convergentGeneratorRank G = some κ) (hi : ℵ₀ ≤ κ) : κ = localWeight G := by
  obtain ⟨X, hX, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  rw [Option.some_inj.mp (hr.symm.trans he)] at hi ⊢
  exact cardinalEqLocalWeight_of_generatesAndConvergesToOneAlongOpenSubgroups_infinite G X
    ⟨hX.1, hX.2.to_alongOpenSubgroups⟩ (setInfinite_of_cardinal_ge_aleph0 X hi)

/-- A profinite group has finite convergent generator rank exactly when
it is topologically finitely generated. -/
theorem convergentGeneratorRank_lt_aleph0_iff {κ : Cardinal.{u}}
    (hr : convergentGeneratorRank G = some κ) :
    κ < ℵ₀ ↔ TopologicallyFinitelyGenerated G := by
  constructor
  · intro hi
    obtain ⟨X, hX, he⟩ := exists_generators_convergentGeneratorRank (G := G)
    rw [Option.some_inj.mp (hr.symm.trans he)] at hi
    have hf : X.Finite := Cardinal.mk_lt_aleph0_iff.mp hi
    exact ⟨hf.toFinset, hf.coe_toFinset.symm ▸ hX.1⟩
  · rintro ⟨s, hs⟩
    exact (convergentGeneratorRank_le_mk hr
      ⟨hs, ConvergesToOne.of_finite s.finite_toSet⟩).trans_lt (Cardinal.mk_lt_aleph0 _)

/-- In the finite-rank case the convergence condition costs no generators. -/
theorem convergentGeneratorRank_of_finitelyGenerated (hf : TopologicallyFinitelyGenerated G) :
    convergentGeneratorRank G = some (topologicalRank G) := by
  obtain ⟨X, hX, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  obtain ⟨Y, hY, hy⟩ := exists_topologicallyGenerates_card_eq_topologicalRank (G := G)
  have hle := topologicalRank_le_mk_of_topologicallyGenerates hX.1
  have ht := hle.trans_lt ((convergentGeneratorRank_lt_aleph0_iff he).mpr hf)
  have hfy : Y.Finite := Cardinal.mk_lt_aleph0_iff.mp (hy.le.trans_lt ht)
  have hm := convergentGeneratorRank_le_mk he ⟨hY, ConvergesToOne.of_finite hfy⟩
  exact he.trans (congrArg some (le_antisymm (hm.trans hy.le) hle))

/-- In the absence of finite generation the rank is exactly local weight. -/
theorem convergentGeneratorRank_of_not_finitelyGenerated
    (hf : ¬TopologicallyFinitelyGenerated G) :
    convergentGeneratorRank G = some (localWeight G) := by
  obtain ⟨_, _, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  exact he.trans (congrArg some (convergentGeneratorRank_eq_localWeight he
    (not_lt.mp (fun h ↦ hf ((convergentGeneratorRank_lt_aleph0_iff he).mp h)))))

/-- Countable convergent generator rank detects the existence of a
countable descending open normal basis. -/
theorem convergentGeneratorRank_le_aleph0_iff {κ : Cardinal.{u}}
    (hr : convergentGeneratorRank G = some κ) :
    κ ≤ ℵ₀ ↔ ProC.HasCountableOpenNormalBasisAtOne G := by
  obtain ⟨X, hX, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  rw [Option.some_inj.mp (hr.symm.trans he)]
  exact cardinal_le_aleph0_iff_hasCountableDescendingOpenNormalChainAtOne X
    ⟨hX.1, hX.2.to_alongOpenSubgroups⟩

end Generation
end ProCGroups
