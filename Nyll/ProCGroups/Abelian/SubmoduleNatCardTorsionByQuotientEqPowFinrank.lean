/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FreeModule.ModN

import Mathlib.Algebra.GroupWithZero.Action.End

/-! # Torsion in a quotient by a lattice -/

@[expose] public section

/-- Multiplication by a nonzero natural number on the ambient vector space identifies
the quotient torsion with the lattice modulo that number. -/
theorem Submodule.natCard_torsionBy_quotient_eq_pow_finrank
    {K : Type*} [DivisionRing K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (L : Submodule ℤ V) [Module.Free ℤ L] [Module.Finite ℤ L]
    (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ)) = n ^ Module.finrank ℤ L := by
  let e : V ≃ₗ[ℤ] V :=
    (DistribMulAction.toAddEquiv₀ V (n : K) (Nat.cast_ne_zero.mpr hn)).toIntLinearEquiv
  have he (v : V) : e v = (n : ℤ) • v := by
    change (n : K) • v = (n : ℤ) • v
    rw [natCast_zsmul, Nat.cast_smul_eq_nsmul K]
  let f : L →ₗ[ℤ] V ⧸ L := L.mkQ.comp (e.symm.toLinearMap.comp L.subtype)
  have hrange : LinearMap.range f = Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ) := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_torsionBy_iff]
    constructor
    · rintro ⟨w, rfl⟩
      change (n : ℤ) • L.mkQ (e.symm (w : V)) = 0
      rw [← map_smul, ← he, e.apply_symm_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact w.property
    · intro hx
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L x
      have hv : e v ∈ L := by
        rw [he, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
        exact hx
      refine ⟨⟨e v, hv⟩, ?_⟩
      change (Submodule.Quotient.mk (e.symm (e v)) : V ⧸ L) = Submodule.Quotient.mk v
      rw [e.symm_apply_apply]
  have hker : LinearMap.ker f = LinearMap.range (LinearMap.lsmul ℤ L (n : ℤ)) := by
    ext w
    change (Submodule.Quotient.mk (e.symm (w : V)) : V ⧸ L) = 0 ↔ ∃ v : L, (n : ℤ) • v = w
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hw
      refine ⟨⟨e.symm (w : V), hw⟩, Subtype.ext ?_⟩
      change (n : ℤ) • e.symm (w : V) = (w : V)
      rw [← he, e.apply_symm_apply]
    · rintro ⟨v, hv⟩
      have hv' : e (v : V) = (w : V) := (he (v : V)).trans (congrArg Subtype.val hv)
      rw [← hv', e.symm_apply_apply]
      exact v.property
  let equiv : ModN L n ≃ₗ[ℤ] Submodule.torsionBy ℤ (V ⧸ L) (n : ℤ) :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans f.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ hrange)
  let : NeZero n := ⟨hn⟩
  rw [← Nat.card_congr equiv.toEquiv, ModN.natCard_eq]
