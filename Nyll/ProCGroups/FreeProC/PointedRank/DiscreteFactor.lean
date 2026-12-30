/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.LocalWeightTheorems

/-!
# The weight bound for an embedding with an extra discrete coordinate
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open scoped Cardinal

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- A closed embedding cannot enlarge the clopen cardinal of the ambient space. -/
theorem rho_le_of_continuous_injective {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) : rho X ≤ rho Y := by
  have he := hf.isClosedEmbedding hi
  rw [rho_eq_of_homeomorph _ _ he.isEmbedding.toHomeomorph]
  exact rho_subtype_le_rho_of_closed _ he.isClosed_range

variable {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {D : Type u} [Group D] [TopologicalSpace D] [DiscreteTopology D]

omit [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] [IsTopologicalGroup B] in
/-- Adjoining a discrete factor preserves the upper bound on local weight. -/
theorem localWeight_prod_discrete_le : localWeight (B × D) ≤ localWeight B := by
  let i : B → B × D := fun b ↦ (b, 1)
  have hc : Continuous i := continuous_id.prodMk continuous_const
  have ho : IsOpenMap i := by
    intro U hU
    have he : i '' U = U ×ˢ ({1} : Set D) := by
      ext ⟨b, d⟩
      constructor
      · rintro ⟨a, ha, h⟩
        rw [← h]
        exact ⟨ha, rfl⟩
      · rintro ⟨hb, hd⟩
        exact ⟨b, hb, Prod.ext rfl (Eq.symm hd)⟩
    rw [he]
    exact hU.prod (isOpen_discrete _)
  exact localWeightAt_image_le_of_continuous_open (x := 1) hc ho

/-- If an infinite compact space embeds into the product of a profinite
group and a finite group, its clopen cardinal is bounded by the local
weight of the first factor. -/
theorem rho_le_of_injective_prod [Infinite X] [Finite D] {f : X → B × D}
    (hf : Continuous f) (hi : Function.Injective f) : rho X ≤ localWeight B := by
  have : Infinite (B × D) := Infinite.of_injective f hi
  have : IsTopologicalGroup D := isTopologicalGroup_of_discreteTopology
  obtain ⟨hw, he⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup (B × D)
  exact ((rho_le_of_continuous_injective hf hi).trans_eq (hw.trans he).symm).trans
    localWeight_prod_discrete_le

end ProCGroups.LocalWeight
