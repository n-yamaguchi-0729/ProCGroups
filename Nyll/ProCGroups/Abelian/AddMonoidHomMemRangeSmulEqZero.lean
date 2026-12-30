/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.GroupTheory.Index

/-! # A cardinality criterion for the image to contain the whole torsion subgroup -/

@[expose] public section

/-- The two cardinal inequalities force the image of the homomorphism to contain
every element of the target killed by `q`. -/
theorem AddMonoidHom.mem_range_of_smul_eq_zero_of_natCard_ker_mul_le_of_natCard_mul_le
    {T J : Type*} [AddCommGroup T] [AddCommGroup J] (f : T →+ J) (q : ℤ) (hT : ∀ t : T, q • t = 0)
    [Finite T] (hfinJ : Finite {x : J // q • x = 0}) (X Y : ℕ) (hY : 0 < Y)
    (hker : Nat.card f.ker * X ≤ Nat.card T * Y) (hJ : Nat.card {x : J // q • x = 0} * Y ≤ X) :
    ∀ x : J, q • x = 0 → x ∈ f.range := by
  let K : AddSubgroup J := (zsmulAddGroupHom q).ker
  let e : {x : J // q • x = 0} ≃ K :=
    Equiv.subtypeEquivRight (fun x ↦ by
      simp only [K, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply])
  let : Finite K := e.finite_iff.mp hfinJ
  have hle : f.range ≤ K := by
    rintro _ ⟨t, rfl⟩
    change q • f t = 0
    rw [← map_zsmul, hT, map_zero]
  have hbound : Nat.card f.ker * (Nat.card K * Y) ≤ Nat.card f.ker * (Nat.card f.range * Y) := by
    rw [← Nat.card_congr e, ← mul_assoc (Nat.card f.ker) (Nat.card f.range) Y,
      AddSubgroup.card_ker_mul_card_range f]
    exact (Nat.mul_le_mul_left (Nat.card f.ker) hJ).trans hker
  have hK : Nat.card K ≤ Nat.card f.range :=
    Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hbound (Nat.card_pos (α := f.ker))) hY
  intro x hx
  rw [AddSubgroup.eq_of_le_of_card_ge hle hK]
  exact (e ⟨x, hx⟩).property
