/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.FreeRank

/-!
# Free groups of rank zero and the trivial class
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

variable (hG : HasOpenNormalBasisInClass C G)

include hG

/-- The trivial pro-`C` group is free on the empty basis. -/
theorem IsFreeOfRank.zero_of_subsingleton [Subsingleton G] : IsFreeOfRank C G 0 := by
  refine ⟨PEmpty.{u + 1}, Cardinal.mk_eq_zero_iff.mpr inferInstance, fun _ ↦ 1,
    hG, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _, ?_, ?_⟩
  · exact top_unique fun a _ ↦ by rw [Subsingleton.elim a 1]; exact Subgroup.one_mem _
  intro A _ _ _ _ _ _ _ φ _ _
  refine ⟨1, ⟨continuous_const, fun x ↦ PEmpty.elim x⟩, ?_⟩
  intro f _
  apply MonoidHom.ext
  intro a
  rw [Subsingleton.elim a 1, map_one, map_one]

omit [CompactSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
/-- If all members of the class are trivial, a Hausdorff pro-`C`
group must be trivial. -/
theorem subsingleton_of_trivial_class (ht : ∀ (A : Type u) [Group A], C A → Subsingleton A) :
    Subsingleton G := by
  have h (g : G) : g = 1 := by
    apply hG.eq_one_of_mem_all_openNormalSubgroupInClass
    intro U
    exact OpenNormalSubgroupInClass.quotientProj_eq_one_iff.mp
      ((ht _ U.property).elim (U.quotientProj g) 1)
  exact ⟨fun a b ↦ (h a).trans (h b).symm⟩

/-- For a class consisting of trivial groups, every indexed family in
a pro-`C` group satisfies the converging universal property. Its indexing
cardinal need not coincide with the minimum number of generators. -/
theorem IsFreeOfRank.of_trivial_class (ht : ∀ (A : Type u) [Group A], C A → Subsingleton A) :
    IsFreeOfRank C G κ := by
  have := subsingleton_of_trivial_class hG ht
  refine ⟨Quotient.out κ, Cardinal.mk_out κ, fun _ ↦ 1, hG, ?_, ?_, ?_⟩
  · intro U
    exact Set.finite_empty.subset fun _ h ↦ (h U.one_mem).elim
  · exact top_unique fun a _ ↦ by rw [Subsingleton.elim a 1]; exact Subgroup.one_mem _
  intro A _ _ _ _ _ _ ha _ _ _
  have := subsingleton_of_trivial_class ha ht
  exact ⟨1, ⟨continuous_const, fun _ ↦ Subsingleton.elim _ _⟩,
    fun _ _ ↦ MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩

end ProCGroups.FreeProC.Characterization
