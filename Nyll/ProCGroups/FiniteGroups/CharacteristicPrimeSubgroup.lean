/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Characteristic prime-power subgroups

The last nonzero derived subgroup is characteristic and abelian. Any
nontrivial Sylow subgroup of it is characteristic in the whole group.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Subgroup

/-- A nontrivial solvable group contains a nontrivial characteristic abelian subgroup. -/
theorem exists_characteristic_abelian (G : Type*) [Group G]
    [hG : Group.IsSolvable G] [Nontrivial G] :
    ∃ D : Subgroup G, D ≠ ⊥ ∧ D.Characteristic ∧ IsMulCommutative D := by
  obtain ⟨n, hn⟩ := hG.solvable
  induction n with
  | zero => exact (top_ne_bot hn).elim
  | succ n ih =>
    by_cases he : Subgroup.derivedSeries G n = ⊥
    · exact ih he
    exact ⟨Subgroup.derivedSeries G n, he, inferInstance, commutator_self_eq_bot_iff.mp hn⟩

/-- A nontrivial finite solvable group has a nontrivial characteristic
abelian subgroup of prime-power order. -/
theorem exists_characteristic_abelian_pGroup (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (A : Subgroup G), p.Prime ∧ A ≠ ⊥ ∧ A.Characteristic ∧
      IsMulCommutative A ∧ IsPGroup p A := by
  obtain ⟨D, hd, hdc, hdcomm⟩ := exists_characteristic_abelian G
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (D.one_lt_card_iff_ne_bot.mpr hd).ne'
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p D := default
  have : P.toSubgroup.Characteristic := P.characteristic_of_normal inferInstance
  refine ⟨p, P.toSubgroup.map D.subtype, hp, ?_, inferInstance, inferInstance,
    P.isPGroup.map D.subtype⟩
  exact fun h ↦ P.ne_bot_of_dvd_card hpd
    ((P.toSubgroup.map_eq_bot_iff_of_injective D.subtype_injective).mp h)

end ProCGroups.FiniteGroups
