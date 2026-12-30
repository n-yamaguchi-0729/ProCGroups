/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CyclicIndexTwo

/-!
# Squares outside a normal cyclic subgroup of index two

Assume a finite 2-group has a unique involution. Every element outside
a self-centralizing cyclic subgroup of index two has order four. All
these elements have the same square, so they invert the subgroup.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups.HasCyclicPrimeTorsion

open _root_.Subgroup

variable {P : Type*} [Group P] [Finite P] {A : Subgroup P} {x y : P}

/-- A group in which all involutions generate the same subgroup has
at most one involution. -/
theorem involution_eq (h : HasCyclicPrimeTorsion 2 P) (hx : x ^ 2 = 1) (hx' : x ≠ 1)
    (hy : y ^ 2 = 1) (hy' : y ≠ 1) : x = y := by
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (h x y hx hy hy')
  change y ^ n = x at hn
  rw [pow_eq_pow_mod _ hy] at hn
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · rw [he, pow_zero] at hn
    exact (hx' hn.symm).elim
  · rwa [he, pow_one, eq_comm] at hn

variable [A.Normal] [IsCyclic A]

/-- The square of a noncentralizing element outside the cyclic
subgroup of index two is the unique involution. -/
theorem square_is_involution (h : HasCyclicPrimeTorsion 2 P) (hP : IsPGroup 2 P)
    (hz : centralizer (A : Set P) = A) (hi : A.index = 2) (hx : x ∉ A) :
    (x ^ 2) ^ 2 = 1 ∧ x ^ 2 ≠ 1 := by
  refine ⟨?_, fun he ↦ hx (h.mem_of_pow_eq_one hP hz he)⟩
  by_contra hn
  let z : A := ⟨x ^ 2, by rw [← hi]; exact A.pow_index_mem x⟩
  have hd : 4 ∣ orderOf z := by
    obtain ⟨n, he⟩ := (hP.to_subgroup A).exists_orderOf_eq_pow z
    rw [he]
    apply pow_dvd_pow 2 (m := 2)
    by_contra! hlt
    have hz' := orderOf_dvd_iff_pow_eq_one.mp (show orderOf z ∣ 2 from
      he.symm ▸ pow_dvd_pow 2 (show n ≤ 1 by omega))
    exact hn (congrArg Subtype.val hz')
  apply hx
  rw [← h.centralizer_fourth_roots hP hz]
  apply mem_centralizer_iff.mpr
  rintro y ⟨hy, hy'⟩
  let b : A := ⟨y, hy⟩
  have hb : zpowers b ≤ zpowers z := by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers]
    exact (orderOf_dvd_of_pow_eq_one (show b ^ 4 = 1 from Subtype.ext hy')).trans hd
  obtain ⟨n, hn⟩ := zpowers_le.mp hb
  have he : (x ^ 2) ^ n = y := congrArg Subtype.val hn
  exact he ▸ ((Commute.pow_self x 2).zpow_left n).eq

/-- Conjugation by an element outside the self-centralizing cyclic
subgroup of index two acts by inversion. -/
theorem acts_by_inversion (h : HasCyclicPrimeTorsion 2 P) (hP : IsPGroup 2 P)
    (hz : centralizer (A : Set P) = A) (hi : A.index = 2) (hx : x ∉ A)
    (hy : y ∈ A) : y * x = x * y⁻¹ := by
  have hy' : y * x ∉ A := fun he ↦ hx ((A.mul_mem_cancel_left hy).mp he)
  obtain ⟨hy₁, hy₂⟩ := h.square_is_involution hP hz hi hy'
  obtain ⟨hx₁, hx₂⟩ := h.square_is_involution hP hz hi hx
  have he := h.involution_eq hy₁ hy₂ hx₁ hx₂
  rw [sq, sq x, ← mul_assoc (y * x), mul_right_cancel_iff] at he
  exact eq_mul_inv_of_mul_eq he

end ProCGroups.FiniteGroups.HasCyclicPrimeTorsion
