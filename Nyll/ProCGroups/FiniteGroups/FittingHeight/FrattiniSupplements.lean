/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Frattini

/-!
# Minimal supplements in finite groups

A supplement minimal by inclusion meets the given subgroup inside
its own Frattini subgroup. This supplies the normal generation bound
for a nilpotent residual without a splitting assumption.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {H K L N : Subgroup G}

/-- A minimal supplement intersects the given subgroup inside its
own Frattini subgroup. -/
theorem le_frattini_of_minimal_supplement
    (h : Minimal (fun M : Subgroup G ↦ H ⊔ M = ⊤) L) :
    H.subgroupOf L ≤ frattini L := by
  rw [frattini, Order.radical]
  refine le_iInf fun M ↦ le_iInf fun hm ↦ ?_
  by_contra hn
  have he : H.subgroupOf L ⊔ M = ⊤ :=
    hm.lt_iff.mp (lt_of_le_not_ge le_sup_right (fun e ↦ hn (le_sup_left.trans e)))
  have he' := congrArg (Subgroup.map L.subtype) he
  rw [Subgroup.map_sup, subgroupOf_map_subtype, Subgroup.map_top, range_subtype] at he'
  have hs : H ⊔ M.map L.subtype = ⊤ := by
    refine top_unique (h.1.ge.trans (sup_le le_sup_left ?_))
    exact he'.ge.trans (sup_le_sup inf_le_left le_rfl)
  have hle := h.2 hs (Subgroup.map_subtype_le M)
  apply hm.ne_top
  apply Subgroup.map_injective L.subtype_injective
  rw [Subgroup.map_top, range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le M) hle

/-- Every subgroup of a finite group has a supplement whose
intersection with it consists of nongenerators of the supplement. -/
theorem exists_frattini_supplement [Finite G] (H : Subgroup G) :
    ∃ L : Subgroup G, H ⊔ L = ⊤ ∧ H.subgroupOf L ≤ frattini L := by
  obtain ⟨L, hl⟩ := (Set.toFinite {M : Subgroup G | H ⊔ M = ⊤}).exists_minimal
    ⟨⊤, sup_top_eq H⟩
  exact ⟨L, hl.1, le_frattini_of_minimal_supplement hl⟩

end ProCGroups.FiniteGroups
