/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.DerivedSeriesBounds
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Mathlib.GroupTheory.Nilpotent

/-!
# Uniform bounds on finite quotients of profinite groups

Solvability and nilpotence require common bounds on the corresponding
series in the finite quotients. These criteria explain the distinction
from prosolvability and pronilpotence in Ribes–Zalesskii, Exercise 2.1.7.
-/

@[expose] public section

namespace ProCGroups.ProC

open ProCGroups.ProC.OpenNormalSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Solvability of a profinite group is equivalent to a uniform bound
on the derived lengths of its finite continuous quotients. -/
theorem isSolvable_iff_uniform_quotient_bound :
    Group.IsSolvable G ↔ ∃ n, ∀ U : OpenNormalSubgroup G,
      Subgroup.derivedSeries (G ⧸ (U : Subgroup G)) n = ⊥ := by
  rw [Group.isSolvable_def]
  apply exists_congr
  intro n
  constructor
  · intro h U
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (U : Subgroup G)),
      h, Subgroup.map_bot]
  · intro h
    refine derivedSeries_eq_bot_of_separating G
      (fun U : OpenNormalSubgroup G ↦ QuotientGroup.mk' (U : Subgroup G)) ?_ h
    intro g hg
    exact eq_of_forall_quotientProj_eq fun U ↦ (hg U).trans (map_one (quotientProj U)).symm

/-- Nilpotence of a profinite group is equivalent to a uniform bound
on the lower central series of its finite continuous quotients. -/
theorem isNilpotent_iff_uniform_quotient_bound :
    Group.IsNilpotent G ↔ ∃ n, ∀ U : OpenNormalSubgroup G,
      (⊤ : Subgroup (G ⧸ (U : Subgroup G))).lowerCentralSeries n = ⊥ := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  apply exists_congr
  intro n
  have he (U : OpenNormalSubgroup G) :
      ((⊤ : Subgroup G).lowerCentralSeries n).map (QuotientGroup.mk' (U : Subgroup G)) =
        (⊤ : Subgroup (G ⧸ (U : Subgroup G))).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  constructor
  · intro h U
    rw [← he U, h, Subgroup.map_bot]
  · intro h
    apply eq_bot_iff.mpr
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply eq_of_forall_quotientProj_eq
    intro U
    rw [map_one]
    exact (Subgroup.map_eq_bot_iff _).mp ((he U).trans (h U)) hg

end ProCGroups.ProC
