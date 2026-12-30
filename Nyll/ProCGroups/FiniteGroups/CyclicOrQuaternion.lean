/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.UniqueInvolution
public import Nyll.ProCGroups.FiniteGroups.QuaternionPresentation

/-!
# Finite p-groups with a unique subgroup of order p

The noncyclic case occurs only at the prime two. We give an
isomorphism with a generalized quaternion group of order at least eight.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups.HasCyclicPrimeTorsion

open _root_.Subgroup Multiplicative

variable {P : Type*} [Group P] [Finite P]

omit [Finite P] in
private theorem half_turn {A : Subgroup P} {n : ℕ} [NeZero n]
    (e : Multiplicative (ZMod (2 * n)) ≃* A) :
    (e (ofAdd (n : ZMod (2 * n)))).val ^ 2 = 1 ∧
    (e (ofAdd (n : ZMod (2 * n)))).val ≠ 1 := by
  constructor
  · have hn : (n : ZMod (2 * n)) + n = 0 := by
      rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    rw [← A.coe_pow, ← map_pow, sq, ← ofAdd_add, hn, ofAdd_zero, map_one]
    rfl
  · intro he
    have hm := e.injective ((show e (ofAdd (n : ZMod (2 * n))) = 1 from
      Subtype.ext he).trans (map_one _).symm)
    have hn := (ZMod.natCast_eq_zero_iff n (2 * n)).mp (congrArg toAdd hm)
    have hp := NeZero.pos n
    have := Nat.le_of_dvd hp hn
    omega

/-- A finite noncyclic 2-group with a unique involution is a
generalized quaternion group. -/
theorem quaternion_of_not_isCyclic (h : HasCyclicPrimeTorsion 2 P)
    (hP : IsPGroup 2 P) (hnc : ¬ IsCyclic P) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (QuaternionGroup (2 ^ k) ≃* P) := by
  obtain ⟨A, hn, ha, hz⟩ := h.exists_selfCentralizing_cyclic hP
  have ht : A ≠ ⊤ := by
    rintro rfl
    exact hnc (isCyclic_of_surjective _ (Subgroup.topEquiv (G := P)).surjective)
  have hi : A.index = 2 := by
    have hu := index_centralizer_fourth_roots_le (A := A)
    rw [h.centralizer_fourth_roots hP hz] at hu
    have hb := A.index_pos
    have he := mt index_eq_one.mp ht
    omega
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr ht)
  obtain ⟨hs, ht'⟩ := h.square_is_involution hP hz hi hx
  have : Nontrivial A := ⟨⟨x ^ 2, by rw [← hi]; exact A.pow_index_mem x⟩, 1,
    fun he ↦ ht' (congrArg Subtype.val he)⟩
  obtain ⟨m, hm, hcard⟩ := (hP.to_subgroup A).nontrivial_iff_card.mp inferInstance
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ'] at hcard
  let e : Multiplicative (ZMod (2 * 2 ^ k)) ≃* A :=
    hcard ▸ zmodCyclicMulEquiv ha
  obtain ⟨he, he'⟩ := half_turn e
  have hi' := nonempty_quaternionEquiv e hi hx
    (fun _ ↦ h.acts_by_inversion hP hz hi hx) (h.involution_eq hs ht' he he')
  refine ⟨k, Nat.pos_of_ne_zero ?_, hi'⟩
  rintro rfl
  rw [pow_zero] at hi'
  obtain ⟨φ⟩ := hi'
  have := QuaternionGroup.quaternionGroup_one_isCyclic
  exact hnc (isCyclic_of_surjective φ φ.surjective)

/-- The cyclic or generalized quaternion dichotomy for finite p-groups
with at most one subgroup of order p. -/
theorem isCyclic_or_quaternion {p : ℕ} [Fact p.Prime] (h : HasCyclicPrimeTorsion p P)
    (hP : IsPGroup p P) : IsCyclic P ∨
      p = 2 ∧ ∃ k : ℕ, 0 < k ∧ Nonempty (QuaternionGroup (2 ^ k) ≃* P) := by
  by_cases he : p = 2
  · subst p
    exact or_iff_not_imp_left.mpr fun hn ↦ ⟨rfl, h.quaternion_of_not_isCyclic hP hn⟩
  · exact Or.inl (h.isCyclic_of_odd hP he)

end ProCGroups.FiniteGroups.HasCyclicPrimeTorsion
