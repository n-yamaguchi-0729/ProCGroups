/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Products
public import Mathlib.Tactic.Group

/-!
# Testing relative commutators on generators

Normality of the first subgroup permits the test on generators in
the second slot even when the proposed bound is not normal. For
normal generators we need normality of the bound as well.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G} {s : Set G}

/-- To bound the commutator with a normal subgroup, it suffices
to test the generators in the other slot. -/
theorem commutator_closure_le [A.Normal] (h : ∀ a ∈ A, ∀ x ∈ s, ⁅a, x⁆ ∈ L) :
    ⁅A, closure s⁆ ≤ L := by
  rw [commutator_le]
  intro a ha x hx
  induction hx using closure_induction generalizing a with
  | mem x hx => exact h a ha x hx
  | one =>
    simp only [commutatorElement_def, mul_one, mul_inv_cancel, inv_one, one_mem]
  | mul x y _ _ ihx ihy =>
    have he : ⁅a, x * y⁆ = ⁅a, y⁆ * ⁅y * a * y⁻¹, x⁆ := by
      simp only [commutatorElement_def]
      group
    rw [he]
    exact L.mul_mem (ihy a ha) (ihx _ (Normal.conj_mem _ ha _))
  | inv x _ ih =>
    have he : ⁅a, x⁻¹⁆ = ⁅x⁻¹ * a * (x⁻¹)⁻¹, x⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [he]
    exact L.inv_mem (ih _ (Normal.conj_mem _ ha _))

/-- A bound by a normal subgroup can be tested on normal generators. -/
theorem commutator_normalClosure_le [A.Normal] [L.Normal]
    (h : ∀ a ∈ A, ∀ x ∈ s, ⁅a, x⁆ ∈ L) : ⁅A, normalClosure s⁆ ≤ L := by
  apply commutator_closure_le
  intro a ha x hx
  obtain ⟨y, hy, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  have hm := Normal.conj_mem _ (h _ (Normal.conj_mem _ ha g⁻¹) y hy) g
  rw [conjugate_commutatorElement] at hm
  simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hm

/-- Any subgroup between `[A,G]` and `A` is normal. -/
theorem normal_of_commutator_le (h : ⁅A, ⊤⁆ ≤ L) (hl : L ≤ A) : L.Normal := by
  constructor
  intro x hx g
  have hg : ⁅g, x⁆ ∈ L := by
    rw [commutator_comm] at h
    exact h (commutator_mem_commutator (mem_top g) (hl hx))
  change MulAut.conj g x ∈ L
  rw [conj_eq_commutatorElement_mul]
  exact L.mul_mem hg hx

end ProCGroups.CommutatorWidth
