/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt

/-! # Integer combinations with zero sums on each fibre -/

@[expose] public section

/-- An integer combination with zero sum on each fibre is a sum of unit differences
between distinct supported terms in the same fibre. -/
theorem Finsupp.exists_list_eq_sum_single_sub_single_of_sum_fibre_eq_zero
    {α β : Type*} [DecidableEq β] (ℓ : α → β) (D : α →₀ ℤ)
    (hD : ∀ b : β, ((D.support.filter fun a => ℓ a = b).sum fun a => D a) = 0) :
    ∃ l : List (α × α), (∀ p ∈ l, ℓ p.1 = ℓ p.2 ∧ p.1 ∈ D.support ∧ p.2 ∈ D.support ∧ p.1 ≠ p.2) ∧
      D = (l.map fun p => (Finsupp.single p.1 1 - Finsupp.single p.2 1 : α →₀ ℤ)).sum := by
  classical
  by_cases hα : Nonempty α
  swap
  · refine ⟨[], fun _ hp ↦ (List.not_mem_nil hp).elim, ?_⟩
    ext a
    exact (hα ⟨a⟩).elim
  let anchor (b : β) : α :=
    if h : ∃ a ∈ D.support, ℓ a = b then h.choose else Classical.choice hα
  have ha (a : α) (h : a ∈ D.support) : anchor (ℓ a) ∈ D.support ∧ ℓ (anchor (ℓ a)) = ℓ a := by
    have hex : ∃ x ∈ D.support, ℓ x = ℓ a := ⟨a, h, rfl⟩
    simpa only [anchor, dite_eq_left hex] using hex.choose_spec
  let block (a : α) : List (α × α) :=
    if a = anchor (ℓ a) then [] else
      if 0 ≤ D a then List.replicate (D a).natAbs (a, anchor (ℓ a))
      else List.replicate (D a).natAbs (anchor (ℓ a), a)
  let diff (p : α × α) : α →₀ ℤ := Finsupp.single p.1 1 - Finsupp.single p.2 1
  have hblock (a : α) : ((block a).map diff).sum = D a • diff (a, anchor (ℓ a)) := by
    by_cases h : a = anchor (ℓ a)
    · have hsingle := congrArg (fun x : α ↦ Finsupp.single x (1 : ℤ)) h
      simp only [block, ite_eq_left h, List.map_nil, List.sum_nil, diff, hsingle, sub_self,
        smul_zero]
    by_cases hnonneg : 0 ≤ D a
    · simp only [block, ite_eq_right h, ite_eq_left hnonneg, List.map_replicate, List.sum_replicate]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg hnonneg]
    · simp only [block, ite_eq_right h, ite_eq_right hnonneg, List.map_replicate,
        List.sum_replicate, diff]
      rw [← natCast_zsmul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg), neg_smul,
        ← smul_neg, neg_sub]
  have hlist (l : List α) : ((l.flatMap block).map diff).sum =
      (l.map fun a ↦ D a • diff (a, anchor (ℓ a))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, hblock, ih, List.map_cons,
        List.sum_cons]
  have hanchors : ∑ a ∈ D.support, D a • Finsupp.single (anchor (ℓ a)) (1 : ℤ) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := D.support.image ℓ)
      (fun a ha ↦ Finset.mem_image_of_mem ℓ ha)]
    apply Finset.sum_eq_zero
    intro b _
    calc
      _ = ∑ a ∈ D.support.filter (fun a ↦ ℓ a = b), D a • Finsupp.single (anchor b) (1 : ℤ) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      _ = 0 := by rw [← Finset.sum_smul, hD b, zero_smul]
  refine ⟨D.support.toList.flatMap block, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, hmem, hp⟩ := List.mem_flatMap.mp hp
    have hmem := Finset.mem_toList.mp hmem
    obtain ⟨hmem', heq⟩ := ha a hmem
    by_cases h : a = anchor (ℓ a)
    · rw [show block a = [] by simp only [block, ite_eq_left h]] at hp
      exact (List.not_mem_nil hp).elim
    by_cases hnonneg : 0 ≤ D a
    · rw [show block a = List.replicate (D a).natAbs (a, anchor (ℓ a)) by
        simp only [block, ite_eq_right h, ite_eq_left hnonneg]] at hp
      obtain rfl := List.eq_of_mem_replicate hp
      exact ⟨heq.symm, hmem, hmem', h⟩
    · rw [show block a = List.replicate (D a).natAbs (anchor (ℓ a), a) by
        simp only [block, ite_eq_right h, ite_eq_right hnonneg]] at hp
      obtain rfl := List.eq_of_mem_replicate hp
      exact ⟨heq, hmem', hmem, Ne.symm h⟩
  · change D = ((D.support.toList.flatMap block).map diff).sum
    rw [hlist, Finset.sum_map_toList]
    simp_rw [diff, smul_sub]
    rw [Finset.sum_sub_distrib, hanchors, sub_zero]
    simp_rw [Finsupp.smul_single_one]
    exact (Finsupp.sum_single D).symm
