/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.LocalWeight.ChiefSteps

/-!
# Images of minimal normal subgroups
-/

@[expose] public section

namespace ProCGroups.LocalWeight.IsChiefStep

variable {A D : Type*} [Group A] [Group D] {K : Subgroup A}

/-- The image of a minimal normal subgroup, if nontrivial, is
minimal among subgroups of the image normal in the target. -/
theorem map_of_ne_bot [K.Normal] (h : IsChiefStep K ⊥) (q : A →* D) (hne : K.map q ≠ ⊥) :
    IsChiefStep (K.map q) ⊥ := by
  refine ⟨inferInstance, bot_lt_iff_ne_bot.mpr hne, ?_⟩
  intro L hl _ ht
  have hk : K ⊓ L.comap q < K := by
    refine lt_of_le_not_ge inf_le_left fun he ↦ ht.not_ge ?_
    exact Subgroup.map_le_iff_le_comap.mpr (he.trans inf_le_right)
  have he := h.2.2 _ inferInstance bot_le hk
  refine le_bot_iff.mp fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := ht.le hy
  have hx' : x ∈ (⊥ : Subgroup A) := he.le ⟨hx, hy⟩
  exact (congrArg q (show x = 1 from hx')).trans (map_one q)

/-- A quotient map injective on a minimal normal subgroup retains
the minimal normal step. -/
theorem map_of_inf_ker_eq_bot [K.Normal] (h : IsChiefStep K ⊥) (q : A →* D)
    (hk : q.ker ⊓ K = ⊥) : IsChiefStep (K.map q) ⊥ := by
  apply h.map_of_ne_bot q
  intro he
  have hl := (K.map_eq_bot_iff).mp he
  rw [inf_eq_right.mpr hl] at hk
  exact h.2.1.ne' hk

/-- Every nontrivial normal subgroup contained in a minimal normal
subgroup is the whole minimal normal subgroup. -/
theorem eq_of_nontrivial (h : IsChiefStep K ⊥) {L : Subgroup A} [L.Normal]
    (hle : L ≤ K) (hne : L ≠ ⊥) : L = K := by
  rcases hle.eq_or_lt with he | ht
  · exact he
  · exact (hne (h.2.2 _ inferInstance bot_le ht)).elim

end ProCGroups.LocalWeight.IsChiefStep
