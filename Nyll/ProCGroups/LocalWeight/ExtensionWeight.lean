/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.OpenNormalWeight

/-!
# Local weight bounds for extensions

In a tower of closed normal subgroups `K ≤ H ≤ M`, the local weight of
`M / K` is at most the sum of the local weights of `M / H` and `H / K`.
Combining ambient separating families also gives an inequality without
any nesting condition, with relative quotients interpreted as quotients
by intersections.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {M H K : Subgroup G}

/-- The local weight bound for the long quotient in a tower. -/
theorem quotientLocalWeight_extension_le [H.Normal] [K.Normal]
    (hm : IsClosed (M : Set G)) (hh : IsClosed (H : Set G)) (hk : IsClosed (K : Set G)) :
    quotientLocalWeight M (K.subgroupOf M) ≤
      quotientLocalWeight M (H.subgroupOf M) + quotientLocalWeight H (K.subgroupOf H) := by
  have : CompactSpace M := hm.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨ι, U, _, hu, hi⟩ := exists_separating_openNormal M H hh
  obtain ⟨τ, V, _, hv, ht⟩ := exists_separating_openNormal H K hk
  refine relativeWeight_le_of_separating_openNormal M K (Sum.elim U V) ?_ ?_ ?_
  · intro x hx hxUV
    exact hv x (hu x hx (fun i ↦ hxUV (.inl i))) (fun j ↦ hxUV (.inr j))
  · exact (one_le_localWeightAt _).trans (self_le_add_right _ _)
  · rw [Cardinal.lift_le, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact add_le_add hi ht

/-- Two successive quotients of local weight less than an infinite
cardinal give a long quotient of local weight less than that cardinal. -/
theorem quotientLocalWeight_extension_lt [H.Normal] [K.Normal]
    (hm : IsClosed (M : Set G)) (hh : IsClosed (H : Set G)) (hk : IsClosed (K : Set G))
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h₁ : quotientLocalWeight M (H.subgroupOf M) < κ)
    (h₂ : quotientLocalWeight H (K.subgroupOf H) < κ) :
    quotientLocalWeight M (K.subgroupOf M) < κ :=
  (quotientLocalWeight_extension_le hm hh hk).trans_lt (Cardinal.add_lt_of_lt hκ h₁ h₂)

end ProCGroups.LocalWeight
