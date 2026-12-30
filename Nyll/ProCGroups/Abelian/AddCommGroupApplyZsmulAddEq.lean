/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring.RingNF
public import StacksFrontier.Algebra.QuadraticMap.CubeRelation

/-! # The cube relation along a translated integral line -/

@[expose] public section

open Stacks.QuadraticMap

private theorem chooseTwo_succ (n : ℤ) :
    (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  have h : (n + 1) * (n + 1 - 1) = n * (n - 1) + n * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ two_ne_zero]

/-- A map satisfying the cube relation has the indicated quadratic expansion along an
integral line, including when the target has two-torsion. -/
theorem AddCommGroup.apply_zsmul_add_eq_of_forall_cube
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] (Λ : M → N)
    (hΛ : ∀ x y z : M,
      Λ (x + y + z) - Λ (x + y) - Λ (x + z) - Λ (y + z) + Λ x + Λ y + Λ z = Λ 0)
    (x y : M) (n : ℤ) :
    Λ (n • x + y) =
      Λ y + n • (Λ (x + y) - Λ y) + (n * (n - 1) / 2) • (Λ (2 • x) - 2 • Λ x + Λ 0) := by
  let Q : M → N := fun z ↦ Λ (z + y) - Λ y
  have hQ (a b c : M) :
      Q (a + b + c) + Q a + Q b + Q c = Q (a + b) + Q (a + c) + Q (b + c) := by
    apply sub_eq_zero.mp
    calc
      _ = (Λ (a + b + (c + y)) - Λ (a + b) - Λ (a + (c + y)) - Λ (b + (c + y)) +
          Λ a + Λ b + Λ (c + y)) -
          (Λ (a + b + y) - Λ (a + b) - Λ (a + y) - Λ (b + y) + Λ a + Λ b + Λ y) := by
        simp only [Q, add_assoc]
        abel
      _ = 0 := by rw [hΛ a b (c + y), hΛ a b y, sub_self]
  let d : N := Λ (2 • x) - 2 • Λ x + Λ 0
  have hd : Q x + Q (-x) = d := by
    have h₂ : Q (2 • x) = Q x + Q x + (Q x + Q (-x)) := by
      simpa only [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul, one_zsmul] using
        map_add_one_zsmul_of_cube hQ 1 x
    calc
      _ = Q (2 • x) - Q x - Q x := by
        rw [h₂]
        abel
      _ = d := by
        apply sub_eq_zero.mp
        calc
          _ = Λ (x + x + y) - Λ (x + x) - Λ (x + y) - Λ (x + y) +
              Λ x + Λ x + Λ y - Λ 0 := by
            simp only [Q, d, two_nsmul]
            abel
          _ = 0 := sub_eq_zero.mpr (hΛ x x y)
  let error (m : ℤ) : N := Q (m • x) - (m • Q x + (m * (m - 1) / 2) • d)
  have hstep (m : ℤ) : error (m + 1) = error m := by
    dsimp only [error]
    rw [map_add_one_zsmul_of_cube hQ, hd, chooseTwo_succ]
    simp only [add_smul, one_smul]
    abel
  have hz : error n = 0 := by
    induction n using Int.induction_on with
    | zero =>
      simp only [error, zero_smul, map_zero_of_cube hQ, zero_mul, Int.zero_ediv, add_zero, sub_self]
    | succ k ih => exact (hstep k).trans ih
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have hline : Q (n • x) = n • Q x + (n * (n - 1) / 2) • d := sub_eq_zero.mp hz
  dsimp only [Q, d] at hline
  refine (sub_eq_iff_eq_add.mp hline).trans ?_
  abel
