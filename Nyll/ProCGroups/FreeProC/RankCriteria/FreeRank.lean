/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.BasisTransport
public import Nyll.ProCGroups.FreeProC.Converging.FreeCovers
public import Nyll.ProCGroups.LocalWeight.ConvergentGeneratorRank

/-!
# Free pro-class groups of a prescribed rank
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

/-- Freeness on an indexing set of size `κ` converging to one.
The universal property is required on generating families, so this
notion applies to formations without subgroup closure. -/
def IsFreeOfRank (C : FiniteGroupClass.{u}) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (κ : Cardinal.{u}) : Prop :=
  ∃ X : Type u, #X = κ ∧ ∃ ι : X → G,
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X G ι

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

namespace IsFreeOfRank

/-- A free group of any rank is pro-`C`. -/
theorem proC (h : IsFreeOfRank C G κ) : HasOpenNormalBasisInClass C G := by
  obtain ⟨_, _, _, hι⟩ := h
  exact hι.hasOpenNormalBasisInClass

/-- One may prescribe any indexing set of the given cardinality. -/
theorem exists_basis (h : IsFreeOfRank C G κ) {X : Type u} (hx : #X = κ) :
    ∃ ι : X → G, IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X G ι := by
  obtain ⟨Y, hy, ι, hι⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp (hx.trans hy.symm)
  exact ⟨ι ∘ e, hι.reindex e⟩

/-- For nontrivial groups over a formation, the cardinality of a
basis is the minimum size of a generating set converging to one. -/
theorem rank_eq [Nontrivial G] (h : IsFreeOfRank C G κ) (hC : C.Formation) :
    convergentGeneratorRank G = some κ := by
  obtain ⟨X, rfl, _, hι⟩ := h
  exact hι.convergentGeneratorRank_eq hC

/-- Freeness of a given rank is invariant under topological isomorphisms. -/
theorem of_equiv (h : IsFreeOfRank C G κ)
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (e : G ≃ₜ* H) :
    IsFreeOfRank C H κ := by
  obtain ⟨X, hx, ι, hι⟩ := h
  exact ⟨X, hx, e ∘ ι, hι.transport e⟩

end IsFreeOfRank

/-- The canonical free object represents the condition of freeness
of rank equal to the size of the given indexing set. -/
theorem isFreeOfRank_iff_nonempty_equiv (hC : C.Formation) (X : Type u) :
    IsFreeOfRank C G (#X) ↔ Nonempty (freeOnSet hC X ≃ₜ* G) := by
  constructor
  · intro h
    obtain ⟨ι, hι⟩ := h.exists_basis (X := X) rfl
    exact ⟨(freeOnSet_isFree hC X).basisEquiv hι (Equiv.refl X)⟩
  · rintro ⟨e⟩
    exact ⟨X, rfl, _, (freeOnSet_isFree hC X).transport e⟩

end ProCGroups.FreeProC.Characterization
