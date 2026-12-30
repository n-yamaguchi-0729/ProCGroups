/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Solvable
public import Nyll.ProCGroups.LocalWeight.ChiefSteps

/-!
# Solvable minimal normal subgroups
-/

@[expose] public section

namespace ProCGroups.LocalWeight.IsChiefStep

variable {A : Type*} [Group A] {N : Subgroup A} [N.Normal]

/-- A proper characteristic subgroup of a minimal normal subgroup
must be trivial. -/
theorem eq_bot_of_characteristic (h : IsChiefStep N ⊥)
    (K : Subgroup N) [K.Characteristic] (hlt : K < ⊤) : K = ⊥ := by
  have ht := Subgroup.map_subtype_lt_map_subtype.mpr hlt
  rw [Subgroup.map_top, Subgroup.range_subtype] at ht
  have he := h.2.2 (K.map N.subtype) inferInstance bot_le ht
  apply Subgroup.map_injective N.subtype_injective
  rw [he, Subgroup.map_bot]

/-- A solvable minimal normal subgroup is abelian. -/
theorem isMulCommutative_of_isSolvable (h : IsChiefStep N ⊥) [Group.IsSolvable N] :
    IsMulCommutative N := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr h.2.1.ne'
  exact (commutator_eq_bot_iff N).mp
    (h.eq_bot_of_characteristic _ (Group.IsSolvable.commutator_lt_top_of_nontrivial N))

end ProCGroups.LocalWeight.IsChiefStep
