/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.LowerPCentralSeries
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Termination of the lower p-central series for finite p-groups

Quotienting by a central subgroup of order `p` lowers the group order.
Once a term lies in this subgroup, the very next term vanishes.
-/

@[expose] public section

namespace ProCGroups

open Subgroup

universe u

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]

/-- A nontrivial finite p-group has a central subgroup of order `p`. -/
theorem exists_central_subgroup_order_prime [Nontrivial G] (hG : IsPGroup p G) :
    ∃ A : Subgroup G, Nat.card A = p ∧ A ≤ center G := by
  have hd := (hG.to_subgroup (center G)).card_eq_or_dvd.resolve_left
    (mt card_eq_one.mp hG.bot_lt_center.ne')
  obtain ⟨A, ha, hc⟩ := Sylow.exists_subgroup_card_pow_prime_le hp.out
    (n := 1) (center G) (by rw [pow_one]; exact hd)
  exact ⟨A, ha.trans (pow_one _), hc⟩

variable [TopologicalSpace G] [DiscreteTopology G]

private theorem exists_lowerPCentral_eq_bot_aux (n : ℕ)
    (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (hn : Nat.card G = n) (hG : IsPGroup p G) :
    ∃ k, lowerPCentral p G k = ⊥ := by
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    cases subsingleton_or_nontrivial G with
    | inl hs =>
      exact ⟨0, bot_unique fun x _ ↦ mem_bot.mpr (hs.elim x 1)⟩
    | inr _ =>
      obtain ⟨A, ha, hc⟩ := exists_central_subgroup_order_prime hG
      have := A.normal_of_le_center hc
      have := QuotientGroup.discreteTopology (isOpen_discrete (A : Set G))
      have hlt : Nat.card (G ⧸ A) < n := by
        rw [← hn, ← A.index_eq_card, ← A.index_mul_card, ha]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) hp.out.one_lt
      obtain ⟨k, hk⟩ := ih _ hlt _ rfl (hG.to_quotient A)
      let q : G →ₜ* G ⧸ A := ⟨QuotientGroup.mk' A, QuotientGroup.continuous_mk⟩
      have hle : lowerPCentral p G k ≤ A := by
        rw [← map_lowerPCentral p q (QuotientGroup.mk'_surjective _) k] at hk
        exact ((Subgroup.map_eq_bot_iff _).mp hk).trans (QuotientGroup.ker_mk' A).le
      refine ⟨k + 1, bot_unique (lowerPStep_le p (isClosed_discrete _) ?_ ?_)⟩
      · intro x hx
        have he : (⟨x, hle hx⟩ : A) ^ Nat.card A = 1 := pow_card_eq_one'
        rw [ha] at he
        exact mem_bot.mpr (congrArg Subtype.val he)
      · exact (commutator_top_right_eq_bot_iff_le_center.mpr (hle.trans hc)).le

/-- In a finite p-group the lower p-central series reaches the trivial subgroup. -/
theorem exists_lowerPCentral_eq_bot (hG : IsPGroup p G) :
    ∃ k, lowerPCentral p G k = ⊥ :=
  exists_lowerPCentral_eq_bot_aux _ G rfl hG

end ProCGroups
