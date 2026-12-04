/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateModuleMap
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Actual torsion coordinates at coprime orders -/

@[expose] public section

noncomputable section

namespace ProCGroups

section AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

private theorem coprime_smul_decomposition
    {n m : ℕ} (h : n.Coprime m) (x : M) :
    n.gcdA m • (n • x) + n.gcdB m • (m • x) = x := by
  have hBezout := congrArg (fun a : ℤ => a • x) (n.gcd_eq_gcd_ab m)
  rw [h.gcd_eq_one, Nat.cast_one, one_zsmul, add_zsmul, mul_comm (n : ℤ),
    mul_comm (m : ℤ), mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul] at hBezout
  exact hBezout.symm

private theorem eq_zero_of_coprime_nsmul_eq_zero
    {n m : ℕ} (h : n.Coprime m) {x : M} (hn : n • x = 0) (hm : m • x = 0) :
    x = 0 := by
  have hx := coprime_smul_decomposition h x
  rw [hn, hm, zsmul_zero, zsmul_zero, zero_add] at hx
  exact hx.symm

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
    Function.Bijective (torsionLevelMap f n) := by
  constructor
  · intro x y he
    have he' : f x.val = f y.val := congrArg Subtype.val he
    have hd : d • (x.val - y.val) = 0 := hker _ (by rw [map_sub, he', sub_self])
    have hn : (n : ℕ) • (x.val - y.val) = 0 := by
      rw [nsmul_sub, x.property, y.property, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_coprime_nsmul_eq_zero h hn hd))
  · intro y
    obtain ⟨z, hz⟩ := hf y.val
    have hd : d • ((n : ℕ) • z) = 0 := hker _ (by rw [map_nsmul, hz, y.property])
    have hdz : (n : ℕ) • (d • z) = 0 := by rwa [← mul_nsmul, Nat.mul_comm, mul_nsmul]
    let x : torsionLevel M n := ⟨(n : ℕ).gcdB d • (d • z), by
      change (n : ℕ) • ((n : ℕ).gcdB d • (d • z)) = 0
      rw [smul_comm (n : ℕ) ((n : ℕ).gcdB d), hdz, zsmul_zero]⟩
    refine ⟨x, Subtype.ext ?_⟩
    change f ((n : ℕ).gcdB d • (d • z)) = y.val
    rw [map_zsmul, map_nsmul, hz]
    have hy := coprime_smul_decomposition h y.val
    rw [y.property, zsmul_zero, zero_add] at hy
    exact hy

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
  constructor
  · intro x y he
    have hAdd : x.1.val + x.2.val = y.1.val + y.2.val := congrArg Subtype.val he
    have hDiff : x.1.val - y.1.val = y.2.val - x.2.val := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact hAdd.trans (add_comm _ _)
    have hn : (n : ℕ) • (x.1.val - y.1.val) = 0 := by
      rw [nsmul_sub, x.1.property, y.1.property, sub_self]
    have hm : (m : ℕ) • (x.1.val - y.1.val) = 0 := by
      rw [hDiff, nsmul_sub, y.2.property, x.2.property, sub_self]
    have h1 := sub_eq_zero.mp (eq_zero_of_coprime_nsmul_eq_zero h hn hm)
    rw [h1] at hAdd
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel hAdd))
  · intro x
    have hnm : ((n : ℕ) * m) • x.val = 0 := x.property
    let u : torsionLevel M n := ⟨(n : ℕ).gcdB (m : ℕ) • ((m : ℕ) • x.val), by
      change (n : ℕ) • ((n : ℕ).gcdB (m : ℕ) • ((m : ℕ) • x.val)) = 0
      rw [smul_comm (n : ℕ) ((n : ℕ).gcdB (m : ℕ)), ← mul_nsmul', hnm, zsmul_zero]⟩
    let v : torsionLevel M m := ⟨(n : ℕ).gcdA (m : ℕ) • ((n : ℕ) • x.val), by
      change (m : ℕ) • ((n : ℕ).gcdA (m : ℕ) • ((n : ℕ) • x.val)) = 0
      rw [smul_comm (m : ℕ) ((n : ℕ).gcdA (m : ℕ)), ← mul_nsmul, hnm, zsmul_zero]⟩
    refine ⟨(u, v), Subtype.ext ?_⟩
    change (n : ℕ).gcdB (m : ℕ) • ((m : ℕ) • x.val) +
      (n : ℕ).gcdA (m : ℕ) • ((n : ℕ) • x.val) = x.val
    rw [add_comm]
    exact coprime_smul_decomposition h x.val

end AddCommGroup

end ProCGroups
