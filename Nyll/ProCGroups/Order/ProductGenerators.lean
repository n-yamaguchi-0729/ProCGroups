/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PadicProducts

/-!
# Generators of binary products

Elements supported in the two factors generate the product as soon
as their respective coordinates generate both factors.
-/

@[expose] public section

namespace ProCGroups.Generation

open ProC

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

private theorem mem_closure_of_map_subset {X : Set G} {Y : Set H} (hX : TopologicallyGenerates X)
    (f : G →ₜ* H) (hf : f '' X ⊆ Y) (x : G) : f x ∈ (Subgroup.closure Y).topologicalClosure := by
  have hx : x ∈ (Subgroup.closure X).topologicalClosure := by
    rw [hX]
    exact Subgroup.mem_top _
  exact Subgroup.topologicalClosure_mono (Subgroup.closure_mono hf)
    (map_mem_closedSubgroupGenerated_image f hx)

/-- Combining generating sets supported on the two axes of a direct product. -/
theorem TopologicallyGenerates.prod {X : Set G} {Y : Set H}
    (hX : TopologicallyGenerates X) (hY : TopologicallyGenerates Y) :
    TopologicallyGenerates
      ((ContinuousMonoidHom.inl G H) '' X ∪ (ContinuousMonoidHom.inr G H) '' Y) := by
  apply top_unique
  rintro ⟨x, y⟩ _
  have hx := mem_closure_of_map_subset hX (ContinuousMonoidHom.inl G H)
    (Set.subset_union_left (t := (ContinuousMonoidHom.inr G H) '' Y)) x
  have hy := mem_closure_of_map_subset hY (ContinuousMonoidHom.inr G H)
    (Set.subset_union_right (s := (ContinuousMonoidHom.inl G H) '' X)) y
  have h := Subgroup.mul_mem _ hx hy
  have he : (ContinuousMonoidHom.inl G H) x * (ContinuousMonoidHom.inr G H) y =
      (x, y) := by
    change (x, (1 : H)) * ((1 : G), y) = _
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  rwa [he] at h

/-- A product of two singly generated groups has the two coordinate generators. -/
theorem TopologicallyGenerates.prod_pair {x : G} {y : H}
    (hx : TopologicallyGenerates {x}) (hy : TopologicallyGenerates {y}) :
    TopologicallyGenerates ({(x, (1 : H)), (1, y)} : Set (G × H)) := by
  have h := hx.prod hy
  rw [Set.image_singleton, Set.image_singleton, Set.singleton_union] at h
  exact h

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- For a non-procyclic profinite group, a generating pair realizes
the least possible cardinality of a generating set. -/
theorem topologicalRank_eq_two_of_pair {x y : G} (h : TopologicallyGenerates {x, y})
    (hn : ¬ HasCyclicOpenNormalBasis G) : topologicalRank G = 2 := by
  apply le_antisymm
  · refine (topologicalRank_le_mk_of_topologicallyGenerates h).trans
      (Cardinal.mk_insert_le.trans ?_)
    rw [Cardinal.mk_singleton, one_add_one_eq_two]
  · rw [Cardinal.two_le_iff_one_lt]
    apply lt_of_not_ge
    intro hr
    obtain ⟨X, hX, hc⟩ := exists_topologicallyGenerates_card_eq_topologicalRank (G := G)
    obtain hE | ⟨g, rfl⟩ :=
      (Cardinal.mk_le_one_iff_set_subsingleton.mp (hc.le.trans hr)).eq_empty_or_singleton
    · exact hn (hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton
        (g := 1) (topologicallyGenerates_mono hX (hE ▸ Set.empty_subset _)))
    · exact hn (hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton hX)

end ProCGroups.Generation
