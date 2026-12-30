/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Data.Int.GCD

/-! # Torsion in the image of a quotient with divisible kernel -/

@[expose] public section

/-- A surjective additive map with an `m`-divisible kernel maps the subgroup killed by
`m` onto the subgroup killed by `m` in the target. -/
theorem AddMonoidHom.map_ker_nsmulAddMonoidHom_eq_ker_of_surjective
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f) (m : ℕ)
    (hdiv : ∀ k : A, f k = 0 → ∃ j : A, f j = 0 ∧ m • j = k) :
    ((nsmulAddMonoidHom (α := A) m).ker).map f = (nsmulAddMonoidHom (α := B) m).ker := by
  let S : AddSubgroup A := (nsmulAddMonoidHom m).ker
  let T : AddSubgroup B := (nsmulAddMonoidHom m).ker
  have hpre : T.comap f = S ⊔ f.ker := by
    apply le_antisymm
    · intro a ha
      change f a ∈ T at ha
      have hma : m • f a = 0 :=
        (AddMonoidHom.mem_ker (f := nsmulAddMonoidHom (α := B) m)).mp ha
      obtain ⟨j, hj, hmj⟩ := hdiv (m • a) (by rw [map_nsmul, hma])
      refine AddSubgroup.mem_sup.mpr ⟨a - j, AddMonoidHom.mem_ker.mpr ?_, j,
        AddMonoidHom.mem_ker.mpr hj, sub_add_cancel a j⟩
      change m • (a - j) = 0
      rw [nsmul_sub, hmj, sub_self]
    · refine sup_le ?_ (AddSubgroup.ker_le_comap f T)
      intro a ha
      change f a ∈ T
      apply (AddMonoidHom.mem_ker (f := nsmulAddMonoidHom (α := B) m)).mpr
      change m • f a = 0
      have hma : m • a = 0 :=
        (AddMonoidHom.mem_ker (f := nsmulAddMonoidHom (α := A) m)).mp ha
      rw [← map_nsmul, hma, map_zero]
  change S.map f = T
  calc
    S.map f = ((S.map f).comap f).map f :=
      (AddSubgroup.map_comap_eq_self_of_surjective hf (S.map f)).symm
    _ = (T.comap f).map f := by rw [AddSubgroup.comap_map_eq, hpre]
    _ = T := AddSubgroup.map_comap_eq_self_of_surjective hf T

theorem AddMonoidHom.exists_nsmul_eq_zero_and_apply_eq_of_surjective_of_forall_ker
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f)
    (m : ℕ) (hdiv : ∀ k : A, f k = 0 → ∃ j : A, f j = 0 ∧ m • j = k)
    (b : B) (hmb : m • b = 0) :
    ∃ a : A, m • a = 0 ∧ f a = b := by
  have hb : b ∈ (nsmulAddMonoidHom m).ker := AddMonoidHom.mem_ker.mpr hmb
  rw [← f.map_ker_nsmulAddMonoidHom_eq_ker_of_surjective hf m hdiv] at hb
  obtain ⟨a, ha, hab⟩ := hb
  exact ⟨a, AddMonoidHom.mem_ker.mp ha, hab⟩

private theorem coprime_smul_decomposition {A : Type*} [AddCommGroup A]
    {n d : ℕ} (h : n.Coprime d) (a : A) :
    n.gcdA d • (n • a) + n.gcdB d • (d • a) = a := by
  have hbezout := congrArg (fun z : ℤ ↦ z • a) (n.gcd_eq_gcd_ab d)
  rw [h.gcd_eq_one, Nat.cast_one, one_zsmul, add_zsmul, mul_comm (n : ℤ),
    mul_comm (d : ℤ), mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul] at hbezout
  exact hbezout.symm

/-- A surjective homomorphism with kernel annihilated by `d` induces a bijection on the
points annihilated by any natural number coprime to `d`. -/
theorem AddMonoidHom.nsmulTorsionMap_bijective_of_coprime
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (d : ℕ)
    (hf : Function.Surjective f) (hker : ∀ a : A, f a = 0 → d • a = 0)
    (n : ℕ) (h : n.Coprime d) :
    Function.Bijective (fun a : {a : A // n • a = 0} ↦
      (⟨f a.val, by rw [← map_nsmul, a.property, map_zero]⟩ : {b : B // n • b = 0})) := by
  constructor
  · intro x y he
    have he' : f x.val = f y.val := congrArg Subtype.val he
    have hd : d • (x.val - y.val) = 0 := hker _ (by rw [map_sub, he', sub_self])
    have hn : n • (x.val - y.val) = 0 := by
      rw [nsmul_sub, x.property, y.property, sub_self]
    have hxy := coprime_smul_decomposition h (x.val - y.val)
    simp only [hn, hd, zsmul_zero, add_zero] at hxy
    exact Subtype.ext (sub_eq_zero.mp hxy.symm)
  · have hdiv (a : A) (ha : f a = 0) : ∃ b : A, f b = 0 ∧ n • b = a := by
      refine ⟨n.gcdA d • a, by rw [map_zsmul, ha, smul_zero], ?_⟩
      have hbezout := coprime_smul_decomposition h a
      rw [hker a ha, zsmul_zero, add_zero] at hbezout
      exact (smul_comm n (n.gcdA d) a).trans hbezout
    intro y
    obtain ⟨a, ha, hfa⟩ := f.exists_nsmul_eq_zero_and_apply_eq_of_surjective_of_forall_ker
      hf n hdiv y.val y.property
    exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩
