/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Perm.Fin

/-! # Deleting an index from a finite permutation -/

@[expose] public section

/-- Deleting an input and its image changes the sign by the parity of their indices. -/
theorem Equiv.Perm.exists_comp_succAbove_eq_succAbove_comp_and_sign_eq
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ k : Fin n, σ (j.succAbove k) = (σ j).succAbove (τ k)) ∧
      Equiv.Perm.sign σ = (-1) ^ ((j : ℕ) + ((σ j) : ℕ)) * Equiv.Perm.sign τ := by
  cases n with
  | zero =>
    refine ⟨1, fun k ↦ k.elim0, ?_⟩
    have hσ : σ = 1 := Equiv.ext fun i ↦
      (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
    have hj : j = 0 := Fin.eq_zero j
    simp only [hσ, hj, Equiv.Perm.one_apply, Fin.val_zero, Nat.add_zero, pow_zero, map_one,
      one_mul]
  | succ n =>
    let ρ : Equiv.Perm (Fin (n + 2)) := σ * (Fin.cycleRange j)⁻¹
    obtain ⟨⟨i, τ⟩, hρ⟩ := (Equiv.Perm.decomposeFin' (n := n)).symm.surjective ρ
    rw [Equiv.Perm.decomposeFin'_symm] at hρ
    have hi : i = σ j := by
      have h := congrArg (fun e : Equiv.Perm (Fin (n + 2)) ↦ e 0) hρ
      change Equiv.Perm.decomposeFin'Symm i τ 0 = σ ((Fin.cycleRange j).symm 0) at h
      simpa only [Equiv.Perm.decomposeFin'Symm_zero, Fin.cycleRange_symm_zero] using h
    rw [hi] at hρ
    refine ⟨τ, fun k ↦ ?_, ?_⟩
    · have h := congrArg (fun e : Equiv.Perm (Fin (n + 2)) ↦ e k.succ) hρ
      change Equiv.Perm.decomposeFin'Symm (σ j) τ k.succ = σ ((Fin.cycleRange j).symm k.succ) at h
      simpa only [Equiv.Perm.decomposeFin'Symm_succ, Fin.cycleRange_symm_succ] using h.symm
    · have hσ : σ = Equiv.Perm.decomposeFin'Symm (σ j) τ * Fin.cycleRange j := by
        rw [hρ]
        change σ = σ * (Fin.cycleRange j)⁻¹ * Fin.cycleRange j
        rw [mul_assoc, inv_mul_cancel, mul_one]
      calc
        Equiv.Perm.sign σ =
            Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm (σ j) τ * Fin.cycleRange j) :=
          congrArg Equiv.Perm.sign hσ
        _ = _ := by
          rw [map_mul, Equiv.Perm.sign_decomposeFin'Symm, Fin.sign_cycleRange, pow_add]
          ac_rfl
