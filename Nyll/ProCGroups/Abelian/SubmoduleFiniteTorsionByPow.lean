/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Index

/-! # Finiteness of higher scalar torsion -/

@[expose] public section

theorem Submodule.finite_torsionBy_pow_of_finite_torsionBy
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a : R)
    (h : Finite (Submodule.torsionBy R M a)) (k : ℕ) :
    Finite (Submodule.torsionBy R M (a ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.torsionBy_one]
    infer_instance
  | succ k ih =>
    let T := Submodule.torsionBy R M (a ^ k)
    let U := Submodule.torsionBy R M (a ^ (k + 1))
    let f : U →+ T :=
      ((DistribSMul.toAddMonoidHom M a).comp U.subtype.toAddMonoidHom).codRestrict T fun x ↦ by
        change a • (x : M) ∈ T
        rw [Submodule.mem_torsionBy_iff, ← mul_smul, ← pow_succ]
        exact (Submodule.mem_torsionBy_iff _ _).mp x.property
    let toTorsion (x : f.ker) : Submodule.torsionBy R M a :=
      ⟨x.val.val, (Submodule.mem_torsionBy_iff _ _).mpr
        (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property))⟩
    have hfker : Finite f.ker := Finite.of_injective toTorsion fun x y hxy ↦
      Subtype.ext (Subtype.ext
        (congrArg (fun z : Submodule.torsionBy R M a ↦ (z : M)) hxy))
    let : Finite T := ih
    exact (f.finite_iff_finite_ker_range).mpr ⟨hfker, inferInstance⟩
