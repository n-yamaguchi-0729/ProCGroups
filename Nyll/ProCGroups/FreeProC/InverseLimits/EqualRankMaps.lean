/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.TrivialClass
public import Nyll.ProCGroups.FreeProC.RankCriteria.FiniteRank

/-!
# Epimorphisms between free groups of equal finite rank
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

namespace IsFreeOfRank

/-- A finitely generated free group admits a free basis of size the
topological rank. This also handles a trivial group originally
presented using a nonempty index type. -/
theorem of_finitelyGenerated (h : IsFreeOfRank C G κ) (hC : C.Formation)
    (hf : TopologicallyFinitelyGenerated G) : IsFreeOfRank C G (topologicalRank G) := by
  rcases subsingleton_or_nontrivial G with ht | ht
  · have hg : TopologicallyGenerates (∅ : Set G) :=
      top_unique fun a _ ↦ by rw [Subsingleton.elim a 1]; exact Subgroup.one_mem _
    have he : topologicalRank G = 0 :=
      bot_unique ((topologicalRank_le_mk_of_topologicallyGenerates hg).trans_eq
        (Cardinal.mk_eq_zero_iff.mpr inferInstance))
    rw [he]
    exact zero_of_subsingleton h.proC
  have he : κ = topologicalRank G := Option.some.inj
    ((h.rank_eq hC).symm.trans (convergentGeneratorRank_of_finitelyGenerated hf))
  exact he ▸ h

/-- An epimorphism between free pro-`C` groups of the same finite
rank is injective. -/
theorem injective_of_surjective {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hF : IsFreeOfRank C F κ) (hG : IsFreeOfRank C G κ) (hκ : κ < ℵ₀)
    (φ : F →ₜ* G) (hφ : Function.Surjective φ) : Function.Injective φ := by
  have hr : convergentGeneratorRank G ≤ some κ := by
    obtain ⟨X, rfl, ι, hι⟩ := hG
    exact convergentGeneratorRank_le_of_family hι.convergesToOneAlongOpenSubgroups
      hι.generates_range
  obtain ⟨e, he⟩ := (hG.hasRankBoundedLiftingProperty hκ).free_cover_equiv hG.proC hr hF hφ
  exact fun x y h ↦ e.injective ((he x).trans (h.trans (he y).symm))

end IsFreeOfRank

end ProCGroups.FreeProC.Characterization
