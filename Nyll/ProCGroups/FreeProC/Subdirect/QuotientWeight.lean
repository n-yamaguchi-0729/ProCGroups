/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ChiefSeriesWeight
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Local weight along transfinite series of closed normal subgroups
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Order
open scoped Cardinal

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Local weight is invariant under topological group isomorphisms. -/
theorem localWeight_congr (e : G ≃ₜ* H) : localWeight G = localWeight H := by
  have h : localWeightAt H (e 1) = localWeightAt G 1 := localWeightAt_homeomorph e.toHomeomorph 1
  rw [map_one] at h
  exact h.symm

variable [CompactSpace G]

/-- The local weight of a quotient can be read in any realization as
a continuous epimorphic image. -/
theorem quotientLocalWeight_of_surjective [T2Space H] (f : G →ₜ* H)
    (hf : Function.Surjective f) {N : Subgroup G} [N.Normal] (hk : f.toMonoidHom.ker = N) :
    quotientLocalWeight G N = localWeight H := by
  rw [quotientLocalWeight_eq_localWeight]
  exact localWeight_congr (ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective f hf hk)

variable [IsTopologicalGroup G]

/-- In the whole group the relative weight is the ordinary quotient weight. -/
theorem quotientLocalWeight_top {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) :
    quotientLocalWeight (⊤ : Subgroup G) (N.subgroupOf ⊤) = quotientLocalWeight G N := by
  have ht : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  have : CompactSpace (⊤ : Subgroup G) := ht.isClosedEmbedding_subtypeVal.compactSpace
  let f : (⊤ : Subgroup G) →ₜ* G ⧸ N :=
    ⟨(QuotientGroup.mk' N).comp (⊤ : Subgroup G).subtype,
      QuotientGroup.continuous_mk.comp continuous_subtypeVal⟩
  rw [quotientLocalWeight_eq_localWeight G N]
  apply quotientLocalWeight_of_surjective f
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨⟨x, Subgroup.mem_top _⟩, rfl⟩
  · ext x
    exact QuotientGroup.eq_one_iff x.val

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- Starting at a small quotient, each prefix of small cardinality
and finite factors gives another small quotient. -/
theorem quotientLocalWeight_lt_of_series {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {μ : Ordinal.{u}} (hμ : μ < κ.ord) (F : Ordinal.{u} → ClosedNormalSubgroupData G)
    (h₀ : quotientLocalWeight G (F 0).toSubgroup < κ)
    (hs : ∀ i < μ, (F (succ i)).toSubgroup ≤ (F i).toSubgroup ∧
      Finite (ClosedNormalSubgroupData.stepQuotient G (F i) (F (succ i))))
    (hl : ∀ j ≤ μ, IsSuccLimit j → (F j).toSubgroup = ⨅ i : Set.Iio j, (F i.val).toSubgroup) :
    quotientLocalWeight G (F μ).toSubgroup < κ := by
  rw [← quotientLocalWeight_top (F μ).isClosed]
  rw [← quotientLocalWeight_top (F 0).isClosed] at h₀
  refine quotientLocalWeight_extension_lt isClosed_univ (F 0).isClosed (F μ).isClosed hκ h₀ ?_
  exact (relativeWeight_le_of_series F hs hl).trans_lt
    (max_lt (Cardinal.one_lt_aleph0.trans_le hκ) (Cardinal.lt_ord.mp hμ))

end ProCGroups.LocalWeight
