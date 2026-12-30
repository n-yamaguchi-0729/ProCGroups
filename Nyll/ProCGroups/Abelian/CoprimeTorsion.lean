/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateModuleMap
public import Mathlib.Data.Nat.GCD.Basic

import Nyll.ProCGroups.Abelian.AddMonoidHomNsmulEqZeroApplyEq
import StacksFrontier.GroupTheory.FiniteAbelian.TorsionByCard

/-! # Actual torsion coordinates at coprime orders -/

@[expose] public section

noncomputable section

namespace ProCGroups

section AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An additive homomorphism restricts to the same torsion level. -/
def torsionLevelMap (f : M →+ N) (n : ℕ+) : torsionLevel M n →+ torsionLevel N n where
  toFun x := ⟨f x.val, by change (n : ℕ) • f x.val = 0; rw [← map_nsmul, x.property, map_zero]⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x.val y.val)

/-- A surjective homomorphism with kernel killed by its degree induces an
isomorphism on the actual torsion points of each coprime order. -/
theorem torsionLevelMap_bijective_of_coprime
    (f : M →+ N) (d : ℕ) (hf : Function.Surjective f)
    (hker : ∀ x : M, f x = 0 → d • x = 0) (n : ℕ+) (h : (n : ℕ).Coprime d) :
    Function.Bijective (torsionLevelMap f n) :=
  f.nsmulTorsionMap_bijective_of_coprime d hf hker n h

/-- The sum of coprime torsion points in the actual product torsion level. -/
def torsionLevelSum (M : Type*) [AddCommGroup M] (n m : ℕ+) :
    torsionLevel M n × torsionLevel M m →+ torsionLevel M (n * m) where
  toFun x := ⟨x.1.val + x.2.val, by
    change ((n : ℕ) * m) • (x.1.val + x.2.val) = 0
    have h₁ : ((n : ℕ) * m) • x.1.val = 0 := by
      rw [mul_nsmul, x.1.property, nsmul_zero]
    have h₂ : ((n : ℕ) * m) • x.2.val = 0 := by
      rw [mul_nsmul', x.2.property, nsmul_zero]
    rw [nsmul_add, h₁, h₂, zero_add]⟩
  map_zero' := Subtype.ext (zero_add 0)
  map_add' x y := Subtype.ext (add_add_add_comm x.1.val y.1.val x.2.val y.2.val)

theorem torsionLevelSum_bijective (M : Type*) [AddCommGroup M] (n m : ℕ+)
    (h : (n : ℕ).Coprime m) : Function.Bijective (torsionLevelSum M n m) := by
  let toIntegerTorsion (d : ℕ+) : torsionLevel M d ≃+ AddSubgroup.torsionBy M (d : ℕ) :=
    AddEquiv.addSubgroupCongr (SetLike.ext fun x ↦ AddSubgroup.torsionBy.nsmul_iff.symm)
  let split := AddSubgroup.torsionByMulAddEquivProd (G := M) h
  let add : torsionLevel M n × torsionLevel M m ≃+ torsionLevel M (n * m) :=
    (((toIntegerTorsion n).prodCongr (toIntegerTorsion m)).trans split.symm).trans
      (toIntegerTorsion (n * m)).symm
  have heq : (add : _ → _) = torsionLevelSum M n m := rfl
  rw [← heq]
  exact add.bijective

end AddCommGroup

end ProCGroups
