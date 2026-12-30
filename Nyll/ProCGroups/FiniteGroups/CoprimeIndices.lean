/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallIntersections
public import Nyll.ProCGroups.FiniteGroups.HallRestriction

/-!
# Subgroups with coprime indices

When G = H K and N is normal in K, containment of N in H implies
containment of N in the normal core of H.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroupClass

variable {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {σ : Set ℕ}

/-- For subgroups of coprime indices, intersection preserves relative index. -/
theorem relIndex_of_coprime (hc : H.index.Coprime K.index) :
    H.relIndex K = H.index :=
  Nat.mul_right_cancel index_pos (index_inf.symm.trans (index_inf_of_coprime hc))

/-- Restriction to a subgroup of coprime index preserves the Hall property. -/
theorem IsFiniteHall.restrict_coprime (h : IsFiniteHall σ H) (hc : H.index.Coprime K.index) :
    IsFiniteHall σ (H.subgroupOf K) := by
  refine ⟨?_, h.2.of_dvd (relIndex_of_coprime hc).dvd⟩
  rw [← inf_subgroupOf_right, Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv]
  exact h.1.of_dvd (card_dvd_of_le inf_le_left)

/-- Two finite-index subgroups of coprime indices factor the finite group. -/
theorem exists_mul_of_coprime_index (hc : H.index.Coprime K.index) (x : G) :
    ∃ a : H, ∃ b : K, x = a.val * b.val := by
  let f : (H ⧸ K.subgroupOf H) → G ⧸ K :=
    Quotient.lift (fun a : H ↦ (QuotientGroup.mk a.val : G ⧸ K))
      (fun a b h ↦ QuotientGroup.eq.mpr
        ((QuotientGroup.leftRel_apply (s := K.subgroupOf H) (x := a) (y := b)).mp h))
  have hi : Function.Injective f := by
    intro y z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
    exact fun h ↦ QuotientGroup.eq.mpr ((QuotientGroup.eq (s := K) (a := a.val)
      (b := b.val)).mp
      (show (QuotientGroup.mk a.val : G ⧸ K) = QuotientGroup.mk b.val from h))
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, relIndex_of_coprime hc.symm⟩).2
  obtain ⟨y, hy⟩ := hs (QuotientGroup.mk x)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  have hb : a.val⁻¹ * x ∈ K := QuotientGroup.eq.mp hy
  exact ⟨a, ⟨_, hb⟩, (mul_inv_cancel_left a.val x).symm⟩

/-- In a factorization by subgroups of coprime indices, any normal
subgroup of one factor contained in the other lies in its core. -/
theorem le_normalCore_of_coprime_index (hc : H.index.Coprime K.index)
    {A : Subgroup K} [ha : A.Normal] (h : A ≤ H.subgroupOf K) :
    A ≤ H.normalCore.subgroupOf K := by
  intro x hx g
  obtain ⟨a, b, rfl⟩ := exists_mul_of_coprime_index hc g
  rw [mul_inv_rev, ← mul_assoc, mul_assoc a.val b.val, mul_assoc a.val (b.val * _)]
  exact H.mul_mem (H.mul_mem a.property (h (ha.conj_mem x hx b))) (H.inv_mem a.property)

end ProCGroups
