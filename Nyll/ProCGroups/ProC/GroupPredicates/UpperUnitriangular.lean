/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper unitriangular groups

For a finite linearly ordered index type we realize the upper
unitriangular group as a subgroup of GL over a commutative ring.
Its entries strictly above the diagonal are arbitrary.
-/

@[expose] public section

namespace ProCGroups

open Matrix

variable (n : Type*) [Fintype n] [LinearOrder n] (R : Type*) [CommRing R]

/-- For two upper triangular matrices, diagonal entries multiply. -/
theorem diagonal_mul_upper {A B : Matrix n n R}
    (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular) (i : n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [ha h, zero_mul]
    · rw [hb h, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- The subgroup of invertible upper triangular matrices with diagonal one. -/
def upperUnitriangular : Subgroup (GL n R) where
  carrier := {A | A.val.IsUpperTriangular ∧ ∀ i, A.val i i = 1}
  one_mem' := ⟨blockTriangular_one, fun i ↦ Matrix.one_apply_eq i⟩
  mul_mem' := by
    intro A B ha hb
    refine ⟨ha.1.mul hb.1, ?_⟩
    intro i
    rw [Units.val_mul, diagonal_mul_upper n R ha.1 hb.1, ha.2, hb.2, one_mul]
  inv_mem' := by
    intro A ha
    have hu : A⁻¹.val.IsUpperTriangular := by
      let := A.invertible
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, ?_⟩
    intro i
    have he := diagonal_mul_upper n R ha.1 hu i
    rw [A.mul_inv, Matrix.one_apply_eq, ha.2, one_mul] at he
    exact he.symm

namespace upperUnitriangular

/-- A matrix in the unitriangular group has determinant one. -/
theorem det_eq_one (A : upperUnitriangular n R) : A.val.val.det = 1 := by
  rw [det_of_isUpperTriangular A.property.1]
  exact Finset.prod_eq_one fun i _ ↦ A.property.2 i

/-- Entries strictly above the diagonal determine a unitriangular matrix. -/
theorem ext_entries {A B : upperUnitriangular n R}
    (h : ∀ i j, i < j → A.val.val i j = B.val.val i j) : A = B := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · exact (A.property.2 i).trans (B.property.2 i).symm
  · exact (A.property.1 hji).trans (B.property.1 hji).symm

/-- Positions strictly above the diagonal. -/
abbrev Position := {ij : n × n // ij.1 < ij.2}

/-- Assigning entries strictly above the diagonal gives a bijection
between unitriangular matrices and functions on these positions. -/
noncomputable def entriesEquiv : upperUnitriangular n R ≃ (Position n → R) := by
  refine Equiv.ofBijective (fun A ij ↦ A.val.val ij.val.1 ij.val.2) ⟨?_, ?_⟩
  · exact fun _ _ h ↦ ext_entries n R fun i j hij ↦ congrFun h ⟨(i, j), hij⟩
  intro x
  let A : Matrix n n R := Matrix.of fun i j ↦
    if h : i < j then x ⟨(i, j), h⟩ else (1 : Matrix n n R) i j
  have hu : A.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp only [A, Matrix.of_apply, dite_eq_right h.not_gt, Matrix.one_apply_ne h.ne']
  have hd (i : n) : A i i = 1 := by
    simp only [A, Matrix.of_apply, dite_eq_right (lt_irrefl i), Matrix.one_apply_eq]
  have hdet : A.det = 1 := (det_of_isUpperTriangular hu).trans
    (Finset.prod_eq_one fun i _ ↦ hd i)
  refine ⟨⟨GeneralLinearGroup.mk'' A (hdet.symm ▸ isUnit_one), hu, hd⟩, ?_⟩
  funext ij
  change A ij.val.1 ij.val.2 = x ij
  exact dite_eq_left ij.property

end upperUnitriangular

end ProCGroups
