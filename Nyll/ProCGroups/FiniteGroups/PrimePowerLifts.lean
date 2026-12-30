/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CentralCommutatorPowers

/-!
# Lifts of elements of prime order modulo a normal cyclic subgroup

An element outside the centralizer fixes only nongenerators of the
cyclic subgroup. Take a root of the inverse of its p-th power and
modify the lift by that root. The resulting p-th power is a central
correction of order at most p.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
  {A : Subgroup P} [IsCyclic A] {g x : P}

/-- An element of a cyclic p-subgroup fixed by a noncentralizing
element of the ambient group has a p-th root in that subgroup. -/
theorem exists_root_of_commute (hP : IsPGroup p P)
    (hg : g ∉ centralizer (A : Set P)) (hx : x ∈ A) (hc : Commute x g) :
    ∃ b ∈ A, b ^ p = x := by
  have he : zpowers (⟨x, hx⟩ : A) ≠ ⊤ := by
    intro he
    apply hg
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨n, hn⟩ := (show (⟨y, hy⟩ : A) ∈ zpowers (⟨x, hx⟩ : A) from
      he.symm ▸ mem_top _)
    have : x ^ n = y := congrArg Subtype.val hn
    exact this ▸ (hc.zpow_left n).eq
  obtain ⟨b, hb⟩ := exists_pow_of_not_generator (hP.to_subgroup A) he
  exact ⟨b.val, b.property, congrArg Subtype.val hb⟩

namespace HasCyclicPrimeTorsion

/-- Modifying a lift of order p modulo a cyclic normal subgroup. -/
theorem exists_adjusted_lift [hn : A.Normal] (h : HasCyclicPrimeTorsion p P)
    (hP : IsPGroup p P) (hg : g ∉ centralizer (A : Set P)) (hg' : g ^ p ∈ A) :
    ∃ b ∈ A, ∃ c ∈ center P, c ^ p = 1 ∧ (b * g) ^ p = c ^ p.choose 2 := by
  obtain ⟨b, hb, he⟩ := exists_root_of_commute hP hg
    (A.inv_mem hg') (Commute.pow_self g p).inv_left
  let c := MulAut.conj g b * b⁻¹
  have hu : MulAut.conj g b ∈ A := hn.conj_mem _ hb _
  have hc : Commute (MulAut.conj g b) b⁻¹ :=
    mem_centralizer_iff.mp (A.le_centralizer (A.inv_mem hb)) _ hu
  have hc' : c ^ p = 1 := by
    unfold c
    rw [hc.mul_pow, ← map_pow, inv_pow, he, map_inv]
    have ht : MulAut.conj g (g ^ p) = g ^ p := by
      rw [MulAut.conj_apply, (Commute.self_pow g p).eq, mul_inv_cancel_right]
    rw [ht, inv_inv, inv_mul_cancel]
  have hz := h.mem_center hP hc'
  refine ⟨b, hb, c, hz, hc', ?_⟩
  have ht : g * b = c * (b * g) := by
    unfold c
    rw [← mul_assoc, inv_mul_cancel_right, MulAut.conj_apply, inv_mul_cancel_right]
  rw [mul_pow_of_central_commutator hz ht, he, inv_mul_cancel, mul_one]

omit [IsCyclic A] in
/-- Every central element lies in a self-centralizing subgroup.
In particular, p-th roots of unity are in any such subgroup. -/
theorem mem_of_pow_eq_one (h : HasCyclicPrimeTorsion p P)
    (hP : IsPGroup p P) (hz : centralizer (A : Set P) = A) (he : x ^ p = 1) :
    x ∈ A := by
  have hm : x ∈ centralizer (A : Set P) :=
    mem_centralizer_iff.mpr fun y _ ↦ mem_center_iff.mp (h.mem_center hP he) y
  rwa [hz] at hm

end HasCyclicPrimeTorsion

end ProCGroups.FiniteGroups
