/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.FreeQuotients
public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Weight
public import Nyll.ProCGroups.FreeProC.RankCriteria.InfiniteBasis
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients

/-!
# Simple ranks of free groups on infinite bases

A cartesian power of a finite simple group, indexed by an infinite
free basis, has local weight the size of that basis. A convergent
generating family of this size gives a continuous epimorphism onto
the power and hence the lower bound for the simple rank.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open LocalWeight FreeProC.Characterization

include hι

/-- **Ribes–Zalesskii, Proposition 8.2.6.** On an infinite free basis,
every simple group in the formation has full multiplicity. -/
theorem simpleRank_free_infinite [Infinite X] (hC : C.Formation)
    {S : Type u} [Group S] [TopologicalSpace S] [DiscreteTopology S] [IsSimpleGroup S]
    (hS : C S) : simpleRank S F = #X := by
  have : Finite S := C.finite hS
  have hpow : HasOpenNormalBasisInClass C (X → S) :=
    HasOpenNormalBasisInClass.pi hC fun _ ↦ .of_finite_discrete_mem hS
  have hw : localWeight (X → S) ≤ #X := by
    rw [SimpleProduct.localWeight_eq_mk (fun _ : X ↦ S), Cardinal.lift_id]
  obtain ⟨a⟩ := (convergentGeneratorRank_le_iff_family X).mp
    (convergentGeneratorRank_le_of_localWeight_le (Cardinal.aleph0_le_mk X) hw)
  obtain ⟨f, hf, _⟩ := exists_epimorphism_on_basis hι hpow a
  have := SimpleProduct.infinite_product (fun _ : X ↦ S)
  have : Infinite F := Infinite.of_surjective f hf
  exact le_antisymm ((simpleRank_le_localWeight S F).trans (hι.mk_eq_localWeight hC).ge)
    (exists_surjective_power_iff.mp ⟨f, hf⟩)

end ProCGroups.NormalSubgroups
