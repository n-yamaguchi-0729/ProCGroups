/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.PadicGeneralLinear
public import Mathlib.Algebra.Exact.Basic

/-!
# Principal congruence subgroups of the p-adic general linear group

The positive-level kernels consist of all matrices I + p^m B, with B
arbitrary over the p-adic integers. Level zero gives the entire group.
We also record the short exact sequences and the intersection of the
kernels.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime]

/-- A p-adic matrix in GL is congruent to the identity exactly when it
can be written as the identity plus a scalar multiple of a matrix. -/
theorem mem_ker_padicReduction_iff_exists (m : ℕ) (A : GL n ℤ_[p]) :
    A ∈ (padicReduction n p m).toMonoidHom.ker ↔
      ∃ B : Matrix n n ℤ_[p], A.val = 1 + (p : ℤ_[p]) ^ m • B := by
  rw [mem_ker_padicReduction_iff]
  constructor
  · intro h
    choose b hb using h
    refine ⟨Matrix.of b, ?_⟩
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, add_comm]
    exact sub_eq_iff_eq_add.mp (hb i j)
  · rintro ⟨B, h⟩ i j
    exact ⟨B i j, by
      rw [h, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

/-- At positive precision the reduction map is local. -/
theorem isLocalHom_toZModPow {m : ℕ} (hm : m ≠ 0) :
    IsLocalHom (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)) := by
  have : Nontrivial (ZMod (p ^ m)) := ZMod.nontrivial_iff.mpr
    (Nat.one_lt_pow hm (Fact.out : p.Prime).one_lt).ne'
  apply IsLocalHom.of_surjective
  intro a
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨(z : ℤ_[p]), map_intCast _ _⟩

/-- Every p-adic matrix congruent to the identity at positive precision
is automatically invertible. -/
theorem isUnit_one_add_pow_smul {m : ℕ} (hm : m ≠ 0) (B : Matrix n n ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) ^ m • B) := by
  let f : ℤ_[p] →+* ZMod (p ^ m) := PadicInt.toZModPow m
  have : IsLocalHom f := isLocalHom_toZModPow p hm
  have hzero : f.mapMatrix ((p : ℤ_[p]) ^ m • B) = 0 := by
    apply Matrix.ext
    intro i j
    change PadicInt.toZModPow m (((p : ℤ_[p]) ^ m • B) i j) = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
      Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  rw [isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit f
  rw [RingHom.map_det, map_add, map_one, hzero, add_zero, det_one]
  exact isUnit_one

/-- **Ribes–Zalesskii, Exercise 2.1.9(1).** The kernel inclusion and
reduction give a short exact sequence of continuous homomorphisms. -/
theorem shortExact_padicReduction (m : ℕ) :
    let f := padicReduction n p m
    let k := ContinuousMonoidHom.subtype f.toMonoidHom.ker
    Function.Injective k ∧ Function.MulExact k f ∧ Function.Surjective f := by
  intro f k
  exact ⟨Subtype.val_injective, MonoidHom.mulExact_iff.mpr (Subgroup.range_subtype _).symm,
    padicReduction_surjective n p m⟩

/-- The principal congruence subgroups have trivial intersection. -/
theorem iInf_ker_padicReduction_eq_bot :
    (⨅ m, (padicReduction n p m).toMonoidHom.ker) = ⊥ :=
  eq_bot_iff.mpr fun _ h ↦ eq_one_of_forall_padicReduction n p (Subgroup.mem_iInf.mp h)

end ProCGroups.GeneralLinear
