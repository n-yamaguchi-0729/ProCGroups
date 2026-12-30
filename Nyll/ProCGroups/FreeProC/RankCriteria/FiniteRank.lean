/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.BoundedRanks
public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.SelfLifting

/-!
# The finite rank lifting criterion for free pro-class groups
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

include hG

/-- A proper lifting test up to a bound on the group's own rank forces
every free cover of that size to be an isomorphism. The implication
from lifting to freeness does not require finiteness of the bound. -/
theorem HasRankBoundedLiftingProperty.free_cover_equiv
    (h : HasRankBoundedLiftingProperty G (.proC C) κ)
    (hr : convergentGeneratorRank G ≤ some κ)
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hf : IsFreeOfRank C F κ) {α : F →ₜ* G} (hα : Function.Surjective α) :
    ∃ e : F ≃ₜ* G, ∀ x, e x = α x := by
  obtain ⟨X, rfl, ι, hι⟩ := hf
  have ha := convergentGeneratorRank_le_of_family hι.convergesToOneAlongOpenSubgroups
    hι.generates_range
  have hp : HasProperLifts G α := h.hasProperLifts hα ⟨hι.hasOpenNormalBasisInClass, hG⟩ hr ha
  exact ⟨hp.equiv, hp.equiv_apply⟩

include hC

/-- A rank-bounded lifting group of rank at most the bound is free. -/
theorem HasRankBoundedLiftingProperty.isFreeOfRank
    (h : HasRankBoundedLiftingProperty G (.proC C) κ)
    (hr : convergentGeneratorRank G ≤ some κ) : IsFreeOfRank C G κ := by
  let X : Type u := Quotient.out κ
  have hx : #X = κ := Cardinal.mk_out κ
  have hf : IsFreeOfRank C (freeOnSet hC X) κ := ⟨X, hx, _, freeOnSet_isFree hC X⟩
  obtain ⟨α, hα⟩ := (exists_free_cover_iff_rank hC hG X).mpr (by rwa [hx])
  obtain ⟨e, _⟩ := h.free_cover_equiv hG hr hf hα
  exact hf.of_equiv e

/-- **Ribes–Zalesskii, Theorem 3.5.8.** A pro-`C` group of finite
generator rank `κ` is free of that rank exactly when all pro-`C`
embedding problems with both generator ranks at most `κ` are solvable. -/
theorem isFreeOfRank_iff_rankBoundedLifting (hr : convergentGeneratorRank G = some κ)
    (hκ : κ < ℵ₀) :
    IsFreeOfRank C G κ ↔ HasRankBoundedLiftingProperty G (.proC C) κ :=
  ⟨fun h ↦ h.hasRankBoundedLiftingProperty hκ, fun h ↦ h.isFreeOfRank hC hG
    (by rw [hr, Option.some_le_some])⟩

/-- Finite-generation formulation with ordinary topological rank. -/
theorem isFreeOfRank_iff_of_finitelyGenerated (hf : TopologicallyFinitelyGenerated G) :
    IsFreeOfRank C G (topologicalRank G) ↔
      HasRankBoundedLiftingProperty G (.proC C) (topologicalRank G) :=
  isFreeOfRank_iff_rankBoundedLifting hC hG (convergentGeneratorRank_of_finitelyGenerated hf)
    (topologicallyFinitelyGenerated_iff_topologicalRank_lt_aleph0.mp hf)

end ProCGroups.FreeProC.Characterization
