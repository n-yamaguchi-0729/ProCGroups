/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Supersolvable
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Normal subgroups of prime order in supersolvable groups

The first nontrivial term of the normal series is cyclic. All its
subgroups are characteristic in it, so a subgroup of prime order is
normal in the full group.
-/

@[expose] public section

namespace ProCGroups

open Subgroup Relation

variable {G : Type*} [Group G]

/-- Every subgroup of a cyclic group is invariant under all endomorphisms. -/
theorem map_le_of_isCyclic [IsCyclic G] (K : Subgroup G) (f : G →* G) : K.map f ≤ K := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hx (f x))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (hx y)
  rw [map_zpow, ← hn, ← zpow_mul, mul_comm n m, zpow_mul]
  exact K.zpow_mem hy _

/-- Subgroups of a cyclic group are characteristic. -/
theorem characteristic_of_isCyclic [IsCyclic G] (K : Subgroup G) : K.Characteristic :=
  characteristic_iff_le_comap.mpr fun e ↦
    map_le_iff_le_comap.mp (map_le_of_isCyclic K e.toMonoidHom)

/-- A series ending in a nontrivial subgroup must have a first nontrivial term. -/
theorem exists_normal_cyclic_of_series {K : Subgroup G}
    (h : ReflTransGen CyclicNormalStep ⊥ K) (hk : K ≠ ⊥) :
    ∃ D : Subgroup G, D.Normal ∧ D ≠ ⊥ ∧ IsCyclic D ∧ D ≤ K := by
  induction h with
  | refl => exact (hk rfl).elim
  | @tail L K _ hl ih =>
    by_cases he : L = ⊥
    · obtain ⟨x, hx⟩ := hl.2.2
      rw [he, bot_sup_eq] at hx
      exact ⟨K, hl.2.1, hk, K.isCyclic_iff_exists_zpowers_eq.mpr ⟨x, hx.symm⟩, le_rfl⟩
    · obtain ⟨D, hd, hd', hdc, hdl⟩ := ih he
      exact ⟨D, hd, hd', hdc, hdl.trans hl.le⟩

/-- Any nontrivial finite supersolvable group has a normal subgroup of prime order. -/
theorem IsSupersolvable.exists_normal_prime [Finite G] [Nontrivial G] (h : IsSupersolvable G) :
    ∃ A : Subgroup G, A.Normal ∧ Nat.Prime (Nat.card A) := by
  obtain ⟨D, hD, hd, hc, _⟩ := exists_normal_cyclic_of_series h top_ne_bot
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (D.one_lt_card_iff_ne_bot.mpr hd).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
  have := characteristic_of_isCyclic (zpowers x)
  refine ⟨(zpowers x).map D.subtype, inferInstance, ?_⟩
  rw [card_map_of_injective D.subtype_injective, Nat.card_zpowers, hx]
  exact hp

end ProCGroups
