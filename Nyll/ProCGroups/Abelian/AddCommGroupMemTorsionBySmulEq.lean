/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Nat.Prime.Basic
import StacksFrontier.GroupTheory.TorsionCardinalityZMod

/-! # Lifting torsion points along multiplication by a prime -/

@[expose] public section

open Submodule

private theorem exists_nsmul_zmod_eq_of_nsmul_eq_zero {a b n : ℕ} (hn : n = a * b)
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ZMod n) (hx : a • x = 0) :
    ∃ y : ZMod n, b • y = x := by
  subst n
  let : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  have hz : ((a * x.val : ℕ) : ZMod (a * b)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
  obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left ha).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  refine ⟨(c : ZMod (a * b)), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]

theorem AddCommGroup.exists_mem_torsionBy_smul_eq_of_card_torsionBy (ℓ : ℕ) [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] (r m : ℕ)
    (hcard : ∀ j ≤ m + 1, Nat.card (torsionBy ℤ M ((ℓ ^ j : ℕ) : ℤ)) = (ℓ ^ j) ^ r)
    (x : M) (hx : x ∈ torsionBy ℤ M ((ℓ ^ m : ℕ) : ℤ)) :
    ∃ y ∈ torsionBy ℤ M ((ℓ ^ (m + 1) : ℕ) : ℤ), ℓ • y = x := by
  classical
  have hp : ℓ.Prime := Fact.out
  obtain ⟨e⟩ := nonempty_torsionBy_addEquiv_pi_zmod (H := M) (r := r)
    (pow_ne_zero (m + 1) hp.ne_zero) fun d hd ↦ by
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact hcard j hj
  let z : torsionBy ℤ M ((ℓ ^ (m + 1) : ℕ) : ℤ) := ⟨x,
    torsionBy_le_torsionBy_of_dvd _ _
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow ℓ (Nat.le_succ m))) hx⟩
  have hz : (ℓ ^ m) • z = 0 := Subtype.ext (by
    change (ℓ ^ m) • x = 0
    rwa [mem_torsionBy_iff, natCast_zsmul] at hx)
  have hzero : (ℓ ^ m) • e z = 0 := by rw [← map_nsmul, hz, map_zero]
  have hlift (i : Fin r) : ∃ y, ℓ • y = e z i :=
    exists_nsmul_zmod_eq_of_nsmul_eq_zero (pow_succ ℓ m) (pow_ne_zero m hp.ne_zero)
      hp.ne_zero _ (congrFun hzero i)
  choose w hw using hlift
  refine ⟨(e.symm w).val, (e.symm w).property, ?_⟩
  have h : ℓ • e.symm w = z := e.injective (by
    rw [map_nsmul, e.apply_symm_apply]
    exact funext hw)
  exact congrArg Subtype.val h
