/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.Variety

/-!
# Fitting height via nilpotent factors

The lower Fitting series is termwise contained in any subnormal
series with nilpotent factors. Its own factors are nilpotent and all
its terms normal, so both formulations of the height agree.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G}

variable [Finite G]

/-- A finite group has Fitting height at most one exactly when
it is nilpotent. -/
theorem lowerFittingSeries_one_eq_bot_iff :
    lowerFittingSeries G 1 = ⊥ ↔ Group.IsNilpotent G := by
  change nilpotentResidual (⊤ : Subgroup G) = ⊥ ↔ _
  rw [nilpotentResidual_eq_bot_iff, isNilpotent_iff_lowerCentralSeries,
    nilpotent_iff_lowerCentralSeries]

/-- Test a nilpotent section without requiring either subgroup
to be normal in the ambient group. -/
theorem nilpotentResidual_le_iff [(K.subgroupOf H).Normal] :
    nilpotentResidual H ≤ K ↔ Group.IsNilpotent (H ⧸ K.subgroupOf H) := by
  have he : (lowerFittingSeries H 1).map H.subtype = nilpotentResidual H := by
    rw [lowerFittingSeries_succ, lowerFittingSeries_zero, map_nilpotentResidual,
      Subgroup.map_top, range_subtype]
  rw [← he, map_le_iff_le_comap]
  exact (lowerFittingSeries_le_iff (N := K.subgroupOf H) 1).trans lowerFittingSeries_one_eq_bot_iff

/-- Every subnormal series with nilpotent factors contains the
corresponding terms of the lower Fitting series. -/
theorem lowerFittingSeries_le_of_subnormal_series {n : ℕ} {S : ℕ → Subgroup G}
    (h₀ : S 0 = ⊤) (hs : ∀ i < n, ∃ _ : ((S (i + 1)).subgroupOf (S i)).Normal,
      Group.IsNilpotent (S i ⧸ (S (i + 1)).subgroupOf (S i))) :
    lowerFittingSeries G n ≤ S n := by
  induction n with
  | zero => exact h₀.ge
  | succ i ih =>
    obtain ⟨hn, hi⟩ := hs i i.lt_succ_self
    exact (nilpotentResidual_mono (ih fun j hj ↦ hs j (hj.trans i.lt_succ_self))).trans
      (nilpotentResidual_le_iff.mpr hi)

/-- **Ribes–Zalesskii, §4.2.** The canonical definition of bounded
Fitting height is equivalent to the existence of a normal series
with nilpotent factors. -/
theorem fittingHeightLE_iff_normal_series {n : ℕ} :
    FiniteGroupClass.fittingHeightLE n G ↔
      ∃ S : ℕ → Subgroup G, S 0 = ⊤ ∧ S n = ⊥ ∧ Antitone S ∧
        (∀ i, (S i).Normal) ∧
        ∀ i < n, ∃ _ : ((S (i + 1)).subgroupOf (S i)).Normal,
          Group.IsNilpotent (S i ⧸ (S (i + 1)).subgroupOf (S i)) := by
  constructor
  · intro h
    refine ⟨lowerFittingSeries G, rfl, h.2, lowerFittingSeries_antitone,
      fun _ ↦ inferInstance, fun i _ ↦ ⟨inferInstance, ?_⟩⟩
    exact nilpotentResidual_le_iff.mp le_rfl
  · rintro ⟨S, h₀, hend, _, _, hs⟩
    exact ⟨inferInstance, bot_unique
      ((lowerFittingSeries_le_of_subnormal_series h₀ hs).trans hend.le)⟩

end ProCGroups.FiniteGroups
