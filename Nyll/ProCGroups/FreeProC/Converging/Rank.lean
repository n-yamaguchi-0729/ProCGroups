/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.NontrivialBasis
public import Nyll.ProCGroups.LocalWeight.LocalWeightTheorems

/-!
# Rank of a free group on a convergent basis

Minimality among generating sets holds at finite rank. At infinite
rank one instead minimizes over generating sets converging to one.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open FiniteGeneration LocalWeight

variable (hC : C.Formation) [Nontrivial F]

include hι hC

/-- Finite generation of a nontrivial free group is equivalent to
finiteness of its convergent basis. -/
theorem finite_iff_finitelyGenerated : Finite X ↔ TopologicallyFinitelyGenerated F := by
  constructor
  · intro h
    exact ⟨(Set.finite_range ι).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact hι.generates_range⟩
  · rintro ⟨s, hs⟩
    exact Cardinal.mk_lt_aleph0_iff.mp (lt_of_le_of_lt
      (hι.mk_le_of_finite_generating_set hC s s.finite_toSet hs)
      (Cardinal.mk_lt_aleph0_iff.mpr inferInstance))

/-- The number of letters of a finite basis equals the least number
of topological generators. -/
theorem mk_eq_topologicalRank [Finite X] : Cardinal.mk X = topologicalRank F := by
  have hle : topologicalRank F ≤ Cardinal.mk X :=
    (topologicalRank_le_mk_of_topologicallyGenerates hι.generates_range).trans Cardinal.mk_range_le
  obtain ⟨Y, hg, he⟩ := exists_topologicallyGenerates_card_eq_topologicalRank (G := F)
  have hy : Finite Y := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt (he.le.trans hle) (Cardinal.mk_lt_aleph0_iff.mpr inferInstance))
  exact le_antisymm ((hι.mk_le_of_finite_generating_set hC Y (Set.finite_coe_iff.mp hy) hg).trans
    he.le) hle

/-- The cardinality of an infinite convergent basis is the local weight. -/
theorem mk_eq_localWeight [Infinite X] : Cardinal.mk X = localWeight F := by
  have hi := (hι.injective_and_ne_one hC).1
  rw [← Cardinal.mk_range_eq ι hi]
  exact cardinalEqLocalWeight_of_generatesAndConvergesToOneAlongOpenSubgroups_infinite F _
    ⟨hι.generates_range, hι.convergesToOneAlongOpenSubgroups.range⟩
    (Set.infinite_range_of_injective hi)

/-- A convergent basis has the least size among all convergent
generating sets. -/
theorem mk_le_of_converging_generators {Y : Set F}
    (hy : GeneratesAndConvergesToOneAlongOpenSubgroups Y) :
    Cardinal.mk X ≤ Cardinal.mk Y := by
  rcases Y.finite_or_infinite with h | h
  · exact hι.mk_le_of_finite_generating_set hC Y h hy.1
  rcases finite_or_infinite X with hX | hX
  · exact (Cardinal.mk_lt_aleph0_iff.mpr hX).le.trans
      (Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr h))
  · rw [hι.mk_eq_localWeight hC,
      cardinalEqLocalWeight_of_generatesAndConvergesToOneAlongOpenSubgroups_infinite F Y hy h]

/-- The optional convergent generator rank is defined and is exactly
the cardinality of the basis. -/
theorem convergentGeneratorRank_eq :
    convergentGeneratorRank F = some (Cardinal.mk X) := by
  have : NonarchimedeanGroup F := Duality.nonarchimedean_of_profinite
  have hg : GeneratesAndConvergesToOne (Set.range ι) :=
    ⟨hι.generates_range, hι.convergesToOneAlongOpenSubgroups.range.to_convergesToOne⟩
  have he := Cardinal.mk_range_eq ι (hι.injective_and_ne_one hC).1
  rw [convergentGeneratorRank, dite_eq_left ⟨_, hg⟩]
  apply congrArg some
  refine le_antisymm (csInf_le' ⟨_, hg, he⟩) (le_csInf ⟨_, _, hg, he⟩ ?_)
  rintro _ ⟨Y, hy, rfl⟩
  exact hι.mk_le_of_converging_generators hC ⟨hy.1, hy.2.to_alongOpenSubgroups⟩

/-- **Ribes–Zalesskii, Lemma 3.3.5(a).** Any two convergent bases of
a nontrivial free group have equal cardinality. -/
theorem basis_card_eq {Y : Type u} {κ : Y → F}
    (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y F κ) :
    Cardinal.mk X = Cardinal.mk Y :=
  Option.some.inj ((hι.convergentGeneratorRank_eq hC).symm.trans
    (hκ.convergentGeneratorRank_eq hC))

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
