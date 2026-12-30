/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.ResidualSupplements
public import Nyll.ProCGroups.FiniteGroups.FittingHeight.SupplementGenerators

/-!
# Normal generation of terms of the lower Fitting series

Project a generating tuple along a supplement of bounded height.
Its normal closure still supplements that subgroup. The resulting
quotient has bounded height, so the tuple normally generates the
whole residual. This avoids a separate splitting theorem.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G} [Finite G]

/-- If the supplement dies after `n` steps, the `n`-th term of
the whole group is contained in the normal factor. -/
theorem lowerFittingSeries_le_of_supplement [N.Normal] (h : N ⊔ L = ⊤)
    {n : ℕ} (hl : lowerFittingSeries L n = ⊥) : lowerFittingSeries G n ≤ N := by
  let q := (QuotientGroup.mk' N).comp L.subtype
  have hs : Function.Surjective q := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N t
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.mp
      (show g ∈ N ⊔ L from h.symm ▸ mem_top _)
    refine ⟨⟨b, hb⟩, ?_⟩
    change QuotientGroup.mk' N b = QuotientGroup.mk' N (a * b)
    have he : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [map_mul, he, one_mul]
  rw [lowerFittingSeries_le_iff, ← map_lowerFittingSeries hs, hl, Subgroup.map_bot]

/-- The normal rank of every lower Fitting term is bounded by the
number of generators of the ambient group. -/
theorem exists_normal_generators_lowerFittingSeries {ι : Type*} {x : ι → G}
    (hx : closure (Set.range x) = ⊤) (n : ℕ) :
    ∃ y : ι → G, normalClosure (Set.range y) = lowerFittingSeries G n := by
  cases n with
  | zero => exact ⟨x, top_unique (hx.ge.trans closure_le_normalClosure)⟩
  | succ n =>
    obtain ⟨L, h, hl⟩ := exists_lowerFittingSeries_supplement G n
    obtain ⟨y, hy, he⟩ := exists_normal_generators_supplement h hx
    exact ⟨y, le_antisymm hy (lowerFittingSeries_le_of_supplement he hl)⟩

end ProCGroups.FiniteGroups
