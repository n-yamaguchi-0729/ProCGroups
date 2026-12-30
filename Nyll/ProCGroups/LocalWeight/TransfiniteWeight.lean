/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ClosedNormalDataAndTransfiniteSeries
public import Nyll.ProCGroups.LocalWeight.OpenNormalWeight

/-!
# Weight bounds from transfinite series

Every finite successor step of a continuous descending series can be
cut out by one ambient open normal subgroup. A single transfinite induction
then gives a separating family for the terminal quotient and for every
earlier quotient.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Order Set
open scoped Cardinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {μ : Ordinal.{u}}

/-- Every element of the starting subgroup passing the open normal tests
at all successor steps belongs to the terminal subgroup. -/
theorem exists_separating_family_of_series
    (F : Ordinal.{u} → ClosedNormalSubgroupData G)
    (hs : ∀ i < μ, (F (succ i)).toSubgroup ≤ (F i).toSubgroup ∧
      Finite (ClosedNormalSubgroupData.stepQuotient G (F i) (F (succ i))))
    (hl : ∀ j ≤ μ, IsSuccLimit j → (F j).toSubgroup =
      ⨅ i : Iio j, (F i.val).toSubgroup) :
    ∃ U : Iio μ → OpenNormalSubgroup G, ∀ x : G, x ∈ (F 0).toSubgroup →
      (∀ i, x ∈ U i) → x ∈ (F μ).toSubgroup := by
  have step (i : Iio μ) : ∃ V : OpenNormalSubgroup G,
      (F (succ i.val)).toSubgroup = (F i.val).toSubgroup ⊓ (V : Subgroup G) := by
    obtain ⟨hle, hf⟩ := hs i.val i.property
    exact closed_normal_subgroup_eq_inter_openNormal_of_finite_index G _ _
      (F (succ i.val)).isClosed hle
  choose U hu using step
  refine ⟨U, fun x hx hxU ↦ ?_⟩
  suffices h : ∀ j ≤ μ, x ∈ (F j).toSubgroup from h μ le_rfl
  intro j
  induction j using Ordinal.limitRecOn with
  | zero => exact fun _ ↦ hx
  | add_one i ih =>
    intro hi
    have hlt : i < μ := (lt_succ i).trans_le hi
    change x ∈ (F (succ i)).toSubgroup
    rw [hu ⟨i, hlt⟩]
    exact ⟨ih hlt.le, hxU _⟩
  | limit j hj ih =>
    intro hjμ
    rw [hl j hjμ hj, Subgroup.mem_iInf]
    exact fun i ↦ ih i.val i.property (i.property.le.trans hjμ)

/-- A relative quotient along a continuous normal series with finite
factors has local weight at most the cardinal of its length, or one if
the series is empty. -/
theorem relativeWeight_le_of_series (F : Ordinal.{u} → ClosedNormalSubgroupData G)
    (hs : ∀ i < μ, (F (succ i)).toSubgroup ≤ (F i).toSubgroup ∧
      Finite (ClosedNormalSubgroupData.stepQuotient G (F i) (F (succ i))))
    (hl : ∀ j ≤ μ, IsSuccLimit j → (F j).toSubgroup =
      ⨅ i : Iio j, (F i.val).toSubgroup) :
    quotientLocalWeight (F 0).toSubgroup
      ((F μ).toSubgroup.subgroupOf (F 0).toSubgroup) ≤ max 1 μ.card := by
  obtain ⟨U, hu⟩ := exists_separating_family_of_series F hs hl
  have : CompactSpace (F 0).toSubgroup :=
    (F 0).isClosed.isClosedEmbedding_subtypeVal.compactSpace
  refine relativeWeight_le_of_separating_openNormal _ _ U hu (le_max_left _ _) ?_
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift]
  exact Cardinal.lift_le.mpr (le_max_right _ _)

namespace TransfiniteClosedNormalSeries

variable {C : FiniteGroupClass.{u}}

/-- The prefix ending at any stage of a series separating the group has
one open normal test per preceding stage. -/
theorem exists_separating_family (S : TransfiniteClosedNormalSeries C G μ)
    {ν : Ordinal.{u}} (hν : ν ≤ μ) :
    ∃ U : Iio ν → OpenNormalSubgroup G,
      ∀ x : G, (∀ i, x ∈ U i) → x ∈ (S.series ν).toSubgroup := by
  obtain ⟨U, hu⟩ := exists_separating_family_of_series (μ := ν) S.series
    (fun i hi ↦ ⟨S.antitone' (le_succ i) ((succ_le_of_lt hi).trans hν),
      C.finite_of_mem (S.step_mem' (hi.trans_le hν))⟩)
    (fun _ hj ↦ S.limit_eq_iInf' (hj.trans hν))
  exact ⟨U, fun x ↦ hu x (S.top_eq.symm ▸ Subgroup.mem_top x)⟩

/-- Every intermediate quotient has local weight bounded by the number
of preceding stages, with the trivial initial quotient of weight one. -/
theorem quotientLocalWeight_le (S : TransfiniteClosedNormalSeries C G μ)
    {ν : Ordinal.{u}} (hν : ν ≤ μ) :
    quotientLocalWeight G (S.series ν).toSubgroup ≤ max 1 ν.card := by
  obtain ⟨U, hu⟩ := S.exists_separating_family hν
  refine quotientLocalWeight_le_of_separating_openNormal _ U hu (le_max_left _ _) ?_
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift]
  exact Cardinal.lift_le.mpr (le_max_right _ _)

/-- **Ribes–Zalesskii, Theorem 2.6.4, converse.** Every nonempty length
bounds the local weight of the group. -/
theorem localWeight_le (S : TransfiniteClosedNormalSeries C G μ) (hμ : μ ≠ 0) :
    localWeight G ≤ μ.card := by
  obtain ⟨U, hu⟩ := S.exists_separating_family (ν := μ) le_rfl
  rw [S.bot_eq] at hu
  refine localWeight_le_of_separating_openNormal U hu
    (Cardinal.one_le_iff_ne_zero.mpr (mt Ordinal.card_eq_zero.mp hμ)) ?_
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift]

end TransfiniteClosedNormalSeries
end ProCGroups.LocalWeight
