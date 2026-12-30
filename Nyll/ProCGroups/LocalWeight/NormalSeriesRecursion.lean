/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ClosedNormalDataAndTransfiniteSeries

/-!
# Transfinite recursion in closed normal subgroups

A prescribed successor relation with a descending choice at each stage
extends to an antitone series by taking intersections at limit ordinals.
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open Order Set

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The intersection of an arbitrary family of closed normal subgroups,
retaining its closedness and normality proofs. -/
noncomputable def ClosedNormalSubgroupData.intersection {ι : Type*}
    (F : ι → ClosedNormalSubgroupData G) : ClosedNormalSubgroupData G where
  toSubgroup := ⨅ i, (F i).toSubgroup
  isClosed' := by
    change IsClosed (↑(⨅ i, (F i).toSubgroup) : Set G)
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i ↦ (F i).isClosed
  normal' := Subgroup.normal_iInf_normal fun i ↦ (F i).normal'

/-- Recursively choose a descending series according to a relation at each
successor stage. At limits the series is continuous in the sense of
intersections. No topological assumptions on the group are needed. -/
theorem exists_descending_normal_series (H : ClosedNormalSubgroupData G)
    (μ : Ordinal.{u})
    (P : Ordinal.{u} → ClosedNormalSubgroupData G → ClosedNormalSubgroupData G → Prop)
    (h : ∀ i < μ, ∀ A : ClosedNormalSubgroupData G,
      ∃ B : ClosedNormalSubgroupData G, B.toSubgroup ≤ A.toSubgroup ∧ P i A B) :
    ∃ F : Ordinal.{u} → ClosedNormalSubgroupData G,
      F 0 = H ∧ Antitone (fun i ↦ (F i).toSubgroup) ∧
      (∀ i < μ, P i (F i) (F (succ i))) ∧
      ∀ j, IsSuccLimit j → (F j).toSubgroup = ⨅ i : Iio j, (F i.val).toSubgroup := by
  classical
  have hnext (i : Ordinal.{u}) (A : ClosedNormalSubgroupData G) :
      ∃ B : ClosedNormalSubgroupData G,
        B.toSubgroup ≤ A.toSubgroup ∧ (i < μ → P i A B) := by
    by_cases hi : i < μ
    · obtain ⟨B, hle, hp⟩ := h i hi A
      exact ⟨B, hle, fun _ ↦ hp⟩
    · exact ⟨A, le_rfl, fun hi' ↦ (hi hi').elim⟩
  choose next hn using hnext
  let lim (j : Ordinal.{u}) (_ : IsSuccLimit j)
      (a : ∀ i < j, ClosedNormalSubgroupData G) :=
    ClosedNormalSubgroupData.intersection (fun i : Iio j ↦ a i.val i.property)
  let F (j : Ordinal.{u}) : ClosedNormalSubgroupData G :=
    Ordinal.limitRecOn (motive := fun _ ↦ ClosedNormalSubgroupData G) j H next lim
  have hs (j) : F (succ j) = next j (F j) :=
    Ordinal.limitRecOn_add_one (motive := fun _ ↦ ClosedNormalSubgroupData G) j H next lim
  have hl (j) (hj : IsSuccLimit j) :
      (F j).toSubgroup = ⨅ i : Iio j, (F i.val).toSubgroup := by
    unfold F
    rw [Ordinal.limitRecOn_limit j H next lim hj]
    rfl
  refine ⟨F, Ordinal.limitRecOn_zero H next lim, ?_, ?_, hl⟩
  · intro i j hij
    change (F j).toSubgroup ≤ (F i).toSubgroup
    induction j using Ordinal.limitRecOn with
    | zero =>
      have he : i = 0 := le_antisymm hij zero_le
      rw [he]
    | add_one j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · change (F (succ j)).toSubgroup ≤ _
        rw [hs]
        exact (hn _ _).1.trans (ih (lt_succ_iff.mp hlt))
    | limit j hj _ =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · rw [hl j hj]
        exact iInf_le (fun t : Iio j ↦ (F t.val).toSubgroup) ⟨i, hlt⟩
  · intro i hi
    rw [hs]
    exact (hn i (F i)).2 hi

end ProCGroups.LocalWeight
