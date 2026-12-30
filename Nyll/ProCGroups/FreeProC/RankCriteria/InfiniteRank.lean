/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteBasis
public import Nyll.ProCGroups.FreeProC.IsomorphismLifting.ProCUniqueness

/-!
# Infinite rank freeness via strong lifting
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

/-- Freeness of infinite rank gives strong lifting. -/
theorem IsFreeOfRank.hasStrongLiftingProperty (h : IsFreeOfRank C G κ)
    (hC : C.Formation) (hκ : ℵ₀ ≤ κ) : HasStrongLiftingProperty G (.proC C) := by
  obtain ⟨X, rfl, ι, hι⟩ := h
  have : Infinite X := Cardinal.aleph0_le_mk_iff.mp hκ
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
  exact hι.hasStrongLiftingProperty hC α hα he

variable (hC : C.Formation) (hG : HasOpenNormalBasisInClass C G)

include hC hG

/-- For a group of infinite local weight, strong lifting implies
freeness of rank equal to the local weight, even without a prior
assumption on its convergent generator rank. -/
theorem HasStrongLiftingProperty.isFreeOfRank
    (h : HasStrongLiftingProperty G (.proC C)) (hw : κ = localWeight G)
    (hκ : ℵ₀ ≤ κ) : IsFreeOfRank C G κ := by
  have : Infinite G := by
    refine ⟨fun hf ↦ ?_⟩
    rw [localWeight_of_finite] at hw
    exact (Cardinal.one_lt_aleph0.trans_le hκ).ne hw.symm
  let X : Type u := Quotient.out κ
  have hx : #X = κ := Cardinal.mk_out κ
  have hi := hκ.trans hx.ge
  have : Infinite X := Cardinal.aleph0_le_mk_iff.mp hi
  obtain ⟨π, hπ⟩ := (exists_free_cover_iff_rank hC hG X).mpr
    (convergentGeneratorRank_le_of_localWeight_le hi (hw.symm.trans hx.symm).le)
  have : Nontrivial (freeOnSet hC X) := hπ.nontrivial
  have hf := freeOnSet_isFree hC X
  have he := (hw.symm.trans hx.symm).trans (hf.mk_eq_localWeight hC)
  obtain ⟨e⟩ := nonempty_equiv_proC hC hG hf.hasOpenNormalBasisInClass h
    (hf.hasStrongLiftingProperty hC) he
  exact ⟨X, hx, _, hf.transport e.symm⟩

/-- **Ribes–Zalesskii, Theorem 3.5.9.** A pro-`C` group of infinite
convergent generator rank is free of that rank if and only if it
has strong lifting over the epimorphisms of pro-`C` groups. -/
theorem isFreeOfRank_iff_strongLifting (hr : convergentGeneratorRank G = some κ)
    (hκ : ℵ₀ ≤ κ) :
    IsFreeOfRank C G κ ↔ HasStrongLiftingProperty G (.proC C) :=
  ⟨fun h ↦ h.hasStrongLiftingProperty hC hκ,
    fun h ↦ h.isFreeOfRank hC hG (convergentGeneratorRank_eq_localWeight hr hκ) hκ⟩

end ProCGroups.FreeProC.Characterization
