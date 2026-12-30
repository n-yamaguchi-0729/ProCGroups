/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.FreeRank

/-!
# Generator bounds by convergent families

For profinite groups the optional minimum is always attained. Its
comparison with a cardinal is therefore equivalent to the existence
of a family on any index set of that size.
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

/-- The convergent generator rank is at most the size of any given
converging generating family, even when that family has repetitions. -/
theorem convergentGeneratorRank_le_of_family {X : Type u} {ι : X → G}
    (hc : FamilyConvergesToOneAlongOpenSubgroups ι)
    (hg : TopologicallyGenerates (Set.range ι)) :
    convergentGeneratorRank G ≤ some (#X) := by
  obtain ⟨Y, _, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  have : NonarchimedeanGroup G := Duality.nonarchimedean_of_profinite
  rw [he, Option.some_le_some]
  exact (convergentGeneratorRank_le_mk he
    ⟨hg, hc.range.to_convergesToOne⟩).trans Cardinal.mk_range_le

/-- Existence of a convergent generating family on a prescribed index
set is equivalent to the corresponding generator rank bound. -/
theorem convergentGeneratorRank_le_iff_family (X : Type u) :
    convergentGeneratorRank G ≤ some (#X) ↔ Nonempty (ConvergingGeneratingMap X G) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ⟩ ↦
    convergentGeneratorRank_le_of_family φ.convergesToOneAlongOpenSubgroups φ.generates⟩
  obtain ⟨Y, hy, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  rw [he, Option.some_le_some] at h
  obtain ⟨e⟩ := (Cardinal.le_def Y X).mp h
  let φ : ConvergingGeneratingMap Y G :=
    ⟨Subtype.val, FamilyConvergesToOneAlongOpenSubgroups.of_set_of_injective
      (by rw [Subtype.range_coe]; exact hy.2.to_alongOpenSubgroups) Subtype.val_injective,
      by rw [Subtype.range_coe]; exact hy.1⟩
  exact ⟨φ.extendOne e⟩

/-- A pro-`C` group has a free cover on `X` precisely when its
convergent generator rank is bounded by the cardinality of `X`. -/
theorem exists_free_cover_iff_rank (hC : C.Formation)
    (hG : HasOpenNormalBasisInClass C G) (X : Type u) :
    (∃ π : freeOnSet hC X →ₜ* G, Function.Surjective π) ↔
      convergentGeneratorRank G ≤ some (#X) := by
  constructor
  · rintro ⟨π, hπ⟩
    have hf := freeOnSet_isFree hC X
    exact convergentGeneratorRank_le_of_family (hf.convergesToOneAlongOpenSubgroups.comp π)
      (topologicallyGenerates_range_comp_of_surjective π hπ _ hf.generates_range)
  · intro hr
    obtain ⟨φ⟩ := (convergentGeneratorRank_le_iff_family X).mp hr
    exact ⟨_, freeCover_surjective hC hG φ⟩

/-- A convergent generating family on a quotient can be obtained by
projecting a minimal family upstairs. -/
theorem convergentGeneratorRank_le_of_surjective
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    convergentGeneratorRank H ≤ convergentGeneratorRank G := by
  obtain ⟨Y, _, he⟩ := exists_generators_convergentGeneratorRank (G := G)
  obtain ⟨φ⟩ := (convergentGeneratorRank_le_iff_family (G := G) Y).mp
    (by rw [he, Option.some_le_some])
  rw [he]
  exact convergentGeneratorRank_le_of_family (φ.convergesToOneAlongOpenSubgroups.comp f)
    (topologicallyGenerates_range_comp_of_surjective f hf _ φ.generates)

end ProCGroups.FreeProC.Characterization
