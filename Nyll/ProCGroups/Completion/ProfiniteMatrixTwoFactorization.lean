/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfiniteIntegerUnitPivot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Elementary factorization of two-by-two profinite integer matrices -/

public section

noncomputable section

namespace Matrix

open ProCGroups.Completion

private theorem of_fin_two_mul {R : Type*} [Semiring R] (a b c d x y z w : R) :
    !![a, b; c, d] * !![x, y; z, w] =
      !![a * x + b * z, a * y + b * w; c * x + d * z, c * y + d * w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

private theorem transvection_fin_two_upper {R : Type*} [CommRing R] (t : R) :
    transvection (0 : Fin 2) 1 t = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

private theorem transvection_fin_two_lower {R : Type*} [CommRing R] (t : R) :
    transvection (1 : Fin 2) 0 t = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

private theorem factorization_of_unit_first_pivot {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (t : R) (u d : Rˣ)
    (hu : (u : R) = A 0 0 + t * A 1 0) (hd : (d : R) = A.det) :
    let s := (↑u⁻¹ : R) * A 1 0
    let z := (↑u⁻¹ : R) * (A 0 1 + t * A 1 1)
    A = transvection 0 1 (-t) * (transvection 1 0 s *
      (!![(u : R), 0; 0, (↑(u⁻¹ * d) : R)] * transvection 0 1 z)) := by
  intro s z
  let c := A 1 0
  let r := A 0 1 + t * A 1 1
  let v : R := ↑(u⁻¹ * d)
  have hs : s * (u : R) = c := by
    change ((↑u⁻¹ : R) * c) * (u : R) = c
    rw [mul_comm _ c, mul_assoc, Units.inv_mul, mul_one]
  have hz : (u : R) * z = r := by
    change (u : R) * ((↑u⁻¹ : R) * r) = r
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hv : (u : R) * v = (d : R) := by
    change (u : R) * ((↑u⁻¹ : R) * (d : R)) = d
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hdet : (u : R) * A 1 1 - c * r = (d : R) := by
    rw [hu, hd, Matrix.det_fin_two]
    dsimp only [c, r]
    ring
  have hbottom : s * r + v = A 1 1 := by
    apply u.isUnit.mul_left_cancel
    rw [mul_add, ← mul_assoc, mul_comm (u : R) s, hs, hv, ← hdet]
    ring
  have ha : (u : R) + (-t) * c = A 0 0 := by
    rw [hu]
    dsimp only [c]
    ring
  have hb : r + (-t) * A 1 1 = A 0 1 := by
    dsimp only [r]
    ring
  have hstep₁ : (!![(u : R), 0; 0, v] : Matrix (Fin 2) (Fin 2) R) * !![1, z; 0, 1] =
      !![(u : R), r; 0, v] := by
    rw [of_fin_two_mul]
    simp only [mul_one, zero_mul, mul_zero, add_zero, zero_add, hz]
  have hstep₂ : (!![1, 0; s, 1] : Matrix (Fin 2) (Fin 2) R) * !![(u : R), r; 0, v] =
      !![(u : R), r; c, A 1 1] := by
    rw [of_fin_two_mul]
    simp only [one_mul, zero_mul, mul_zero, add_zero, hs, hbottom]
  rw [transvection_fin_two_upper, transvection_fin_two_lower, transvection_fin_two_upper,
    hstep₁, hstep₂, of_fin_two_mul]
  simp only [one_mul, zero_mul, zero_add, ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- An invertible two-by-two matrix over the profinite integers is the product
of three elementary shears and a diagonal with unit entries. -/
theorem exists_transvection_diagonal_factorization_profiniteInteger
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : IsUnit A.det) :
    ∃ (t s z : ProfiniteInteger) (u d : ProfiniteIntegerˣ), (d : ProfiniteInteger) = A.det ∧
      A = transvection 0 1 t * (transvection 1 0 s *
        (!![(u : ProfiniteInteger), 0; 0, (↑(u⁻¹ * d) : ProfiniteInteger)] *
          transvection 0 1 z)) := by
  let d := hA.unit
  have hd : (d : ProfiniteInteger) = A.det := hA.unit_spec
  have h : A 0 0 * ((↑d⁻¹ : ProfiniteInteger) * A 1 1) +
      A 1 0 * (-(↑d⁻¹ : ProfiniteInteger) * A 0 1) = 1 := by
    calc
      _ = (↑d⁻¹ : ProfiniteInteger) * A.det := by rw [Matrix.det_fin_two]; ring
      _ = 1 := by rw [← hd, Units.inv_mul]
  obtain ⟨t, ht⟩ := profiniteInteger_exists_unit_pivot _ _ _ _ h
  let u := ht.unit
  exact ⟨-t, _, _, u, d, hd, factorization_of_unit_first_pivot A t u d ht.unit_spec hd⟩

/-- A determinant-one diagonal in rank two is a product of four shears. -/
theorem fin_two_diagonal_unit_eq_transvections {R : Type*} [CommRing R] (u : Rˣ) :
    (!![(u : R), 0; 0, (↑u⁻¹ : R)] : Matrix (Fin 2) (Fin 2) R) =
      transvection 0 1 ((u : R) - 1) * transvection 1 0 1 *
        transvection 0 1 ((↑u⁻¹ : R) - 1) * transvection 1 0 (-(u : R)) := by
  rw [transvection_fin_two_upper, transvection_fin_two_lower, transvection_fin_two_upper,
    transvection_fin_two_lower, of_fin_two_mul, of_fin_two_mul]
  simp only [mul_one, one_mul, mul_zero, add_zero, zero_add, sub_add_cancel]
  have h₀ : (1 : R) + ((u : R) - 1) = u := by ring
  have h₁ : (u : R) * ((↑u⁻¹ : R) - 1) + ((u : R) - 1) = 0 := by
    rw [mul_sub, Units.mul_inv, mul_one]
    ring
  rw [h₀, h₁, of_fin_two_mul]
  simp only [mul_one, zero_mul, mul_zero, zero_add, add_zero, mul_neg,
    Units.inv_mul, add_neg_cancel, neg_zero]

end Matrix
