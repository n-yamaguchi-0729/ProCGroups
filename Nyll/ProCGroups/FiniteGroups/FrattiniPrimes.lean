/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallComplements
public import Mathlib.GroupTheory.Frattini

/-!
# Prime divisors of the finite Frattini quotient

The Frattini argument and Schur–Zassenhaus together show that no
nontrivial Sylow subgroup can lie inside the Frattini subgroup.
-/

@[expose] public section

namespace ProCGroups

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- A Sylow subgroup contained in the Frattini subgroup is trivial. -/
theorem sylow_eq_bot_of_le_frattini (P : Sylow p G) (hP : P.toSubgroup ≤ frattini G) :
    P.toSubgroup = ⊥ := by
  have : P.toSubgroup.Normal :=
    normalizer_eq_top_iff.mp (frattini_nongenerating (P.normalizer_sup_eq_top' hP))
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime (N := P.toSubgroup)
    P.card_coprime_index
  have hh : K = ⊤ := frattini_nongenerating
    (top_unique (hK.symm.sup_eq_top.ge.trans (sup_le_sup_left hP K)))
  exact bot_unique fun _ hx ↦ mem_bot.mpr (disjoint_def.mp hK.disjoint hx
    (hh.symm ▸ mem_top _))

/-- The prime divisors of a finite group and of its Frattini quotient coincide. -/
theorem dvd_frattini_index_iff : p ∣ (frattini G).index ↔ p ∣ Nat.card G := by
  refine ⟨fun h ↦ dvd_trans h (frattini G).index_dvd_card, fun h ↦ ?_⟩
  by_contra hn
  let P : Sylow p G := default
  let q := QuotientGroup.mk' (frattini G)
  have he : P.toSubgroup.map q = ⊥ := by
    apply card_eq_one.mp
    exact (P.isPGroup.map q).card_eq_or_dvd.resolve_right fun hd ↦
      hn (dvd_trans hd (P.toSubgroup.map q).card_subgroup_dvd_card)
  exact P.ne_bot_of_dvd_card h (sylow_eq_bot_of_le_frattini P
    ((P.toSubgroup.map_eq_bot_iff.mp he).trans (QuotientGroup.ker_mk' _).le))

end ProCGroups
