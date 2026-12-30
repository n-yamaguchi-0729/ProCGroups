/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ChiefSeries
public import Nyll.ProCGroups.LocalWeight.ExtensionWeight
public import Nyll.ProCGroups.LocalWeight.TransfiniteWeight

/-!
# Transfinite chief series for closed normal subgroups

Ribes–Zalesskii, Corollary 2.6.5. In the infinite case the series starts
with the specified closed normal subgroup and has length the initial
ordinal of its local weight. Its intermediate quotients satisfy the
strict local weight bound in every larger closed normal subgroup.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open ProC Order
open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {C : FiniteGroupClass.{u}} {H : ClosedNormalSubgroupData G}

omit [T2Space G] in
/-- **Ribes–Zalesskii, Corollary 2.6.5(a–c).** Every closed normal subgroup
has a continuous chief series normal in the ambient group, with pro-`C`
terms and finite successor factors in `C`. -/
theorem exists_chiefSeries (hC : C.NormalSubgroupClosed) (hq : C.QuotientClosed)
    (hG : HasOpenNormalBasisInClass C G) (H : ClosedNormalSubgroupData G) :
    Nonempty (TransfiniteChiefSeries C H (max ℵ₀ (localWeight H.toSubgroup)).ord) := by
  obtain ⟨ι, U, hi, hu, hcard⟩ := exists_separating_openNormal
    H.toSubgroup (⊥ : Subgroup G) isClosed_singleton
  have hle : quotientLocalWeight H.toSubgroup ((⊥ : Subgroup G).subgroupOf H.toSubgroup) ≤
      localWeight H.toSubgroup :=
    localWeightAt_image_le_of_continuous_open QuotientGroup.continuous_mk
      QuotientGroup.isOpenMap_coe
  exact exists_chiefSeries_of_separating_family hC hq hG H U hu (le_max_left _ _)
    ((hcard.trans hle).trans (le_max_right _ _))

namespace TransfiniteChiefSeries

/-- Prefix length bounds the local weight of each intermediate quotient
of the starting subgroup. -/
theorem relativeWeight_le {μ : Ordinal.{u}} (S : TransfiniteChiefSeries C H μ)
    {ν : Ordinal.{u}} (hν : ν ≤ μ) :
    quotientLocalWeight H.toSubgroup ((S.series ν).toSubgroup.subgroupOf H.toSubgroup)
      ≤ max 1 ν.card := by
  have h := relativeWeight_le_of_series (μ := ν) S.series
    (fun i hi ↦ ⟨S.antitone (le_succ i), C.finite_of_mem (S.step_mem i (hi.trans_le hν))⟩)
    (fun j _ ↦ S.limit_eq j)
  rwa [S.start_eq] at h

/-- **Ribes–Zalesskii, Corollary 2.6.5(e).** For an infinite starting
subgroup and the indicated length, a small initial quotient forces all
earlier quotients to remain small. Relative quotients also cover an
ambient closed subgroup not containing the starting subgroup. -/
theorem relativeWeight_lt [Infinite H.toSubgroup]
    (S : TransfiniteChiefSeries C H (localWeight H.toSubgroup).ord)
    {M : Subgroup G} (hm : IsClosed (M : Set G))
    (hsmall : quotientLocalWeight M (H.toSubgroup.subgroupOf M) < localWeight G)
    {ν : Ordinal.{u}} (hν : ν < (localWeight H.toSubgroup).ord) :
    quotientLocalWeight M ((S.series ν).toSubgroup.subgroupOf M) < localWeight G := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  have hi := aleph0_le_localWeight_of_infinite_profiniteGroup H.toSubgroup
  have hle := localWeight_subgroup_le H.toSubgroup
  refine quotientLocalWeight_extension_lt hm H.isClosed (S.series ν).isClosed
    (hi.trans hle) hsmall ?_
  exact ((S.relativeWeight_le hν.le).trans_lt
    (max_lt (Cardinal.one_lt_aleph0.trans_le hi) (Cardinal.lt_ord.mp hν))).trans_le hle

end TransfiniteChiefSeries

/-- For an infinite closed normal subgroup the initial ordinal of its local
weight suffices, even with all strict steps maximal. -/
theorem exists_chiefSeries_of_infinite (hC : C.NormalSubgroupClosed) (hq : C.QuotientClosed)
    (hG : HasOpenNormalBasisInClass C G) (H : ClosedNormalSubgroupData G)
    [Infinite H.toSubgroup] :
    Nonempty (TransfiniteChiefSeries C H (localWeight H.toSubgroup).ord) := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  have h := exists_chiefSeries hC hq hG H
  rwa [max_eq_right (aleph0_le_localWeight_of_infinite_profiniteGroup H.toSubgroup)] at h

end ProCGroups.LocalWeight
