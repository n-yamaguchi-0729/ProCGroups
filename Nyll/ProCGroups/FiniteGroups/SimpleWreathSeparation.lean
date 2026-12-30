/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleWreathQuotients

/-!
# Failure of separation of wreath products by simple quotients

A nontrivial base element supported at a moved point differs from its
conjugate. Nonabelian simple quotients kill both, whereas abelian
quotients give them the same image.
-/

@[expose] public section

namespace ProCGroups.WreathProducts

open SemidirectProduct FiniteGroupClass

universe u

variable {X B : Type u} [Group B] [MulAction B X]

/-- A nontrivial action and nontrivial coefficients rule out the wreath
product being a direct product of finite simple groups of any kind. -/
theorem not_simpleProducts_of_moved (A : Type u) [Group A] [Nontrivial A]
    (Δ : FiniteGroupClass.{u}) {i : X} {b : B} (hb : b • i ≠ i) :
    ¬simpleProducts Δ (PermutationalWreathProduct A X B) := by
  classical
  intro hw
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  let x : X → A := Pi.mulSingle i a
  let y : PermutationalWreathProduct A X B := inl x
  let z : PermutationalWreathProduct A X B := inr b * y * inr b⁻¹
  have hne : y * z⁻¹ ≠ 1 := by
    rw [Ne, mul_inv_eq_one]
    change inl x ≠ (inr b * inl x * inr b⁻¹ : PermutationalWreathProduct A X B)
    rw [← inl_aut, Ne, inl_inj]
    intro he
    have h := congrFun he i
    change x i = x (b⁻¹ • i) at h
    have hbi : b⁻¹ • i ≠ i := fun h ↦ hb (inv_smul_eq_iff.mp h).symm
    rw [show x i = a from Pi.mulSingle_eq_same _ _,
      show x (b⁻¹ • i) = 1 from Pi.mulSingle_eq_of_ne hbi _] at h
    exact ha h
  obtain ⟨S, g, hs, _, f, hf, hsep⟩ := hw.2 _ hne
  apply hsep
  rw [map_mul, map_inv, mul_inv_eq_one]
  change f y = f (inr b * y * inr b⁻¹)
  rw [map_mul, map_mul, map_inv, map_inv]
  by_cases ht : IsMulCommutative S
  · rw [mul_comm' (f _) (f y), mul_inv_cancel_right]
  · have hy : f y = 1 := map_inl_eq_one_of_moved hf ht hb
      (fun _ hj ↦ Pi.mulSingle_eq_of_ne (M := fun _ : X ↦ A) hj a)
    rw [hy, mul_one, mul_inv_cancel]

end ProCGroups.WreathProducts
