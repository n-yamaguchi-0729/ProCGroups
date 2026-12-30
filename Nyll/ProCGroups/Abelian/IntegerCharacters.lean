/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Finitely generated groups whose integer characters are detected at one element -/

public section

noncomputable section

universe u

open scoped DirectSum

namespace ProCGroups.Abelian

variable {A : Type u} [AddCommGroup A]

/-- There are no nonzero homomorphisms from a finite group to the integers. -/
theorem intHom_zero_of_finite [Finite A] (g : A →+ ℤ) (a : A) : g a = 0 := by
  have he := congrArg g (card_nsmul_eq_zero' (x := a))
  rw [map_nsmul, map_zero, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr Nat.card_pos.ne')

/-- A homomorphism into the integers vanishing at a positive-degree
element is zero whenever the kernel of degree is finite. -/
theorem intHom_zero_of_finite_ker (d : A →+ ℤ) [Finite d.ker] (a : A) (ha : d a ≠ 0)
    (g : A →+ ℤ) (hg : g a = 0) : g = 0 := by
  ext b
  have h : d a • b - d b • a ∈ d.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_id, Int.cast_id, mul_comm, sub_self]
  have he : g (d a • b - d b • a) = 0 :=
    intHom_zero_of_finite (g.comp d.ker.subtype) ⟨_, h⟩
  rw [map_sub, map_zsmul, map_zsmul, hg, smul_zero, sub_zero, zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ha

/-- In the infinite case, detection on one element forces the free
factor to be exactly one copy of the integers. -/
theorem exists_int_prod_finite [Module.Finite ℤ A] [Infinite A] (a : A)
    (h : ∀ g : A →+ ℤ, g a = 0 → g = 0) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B), Nonempty (A ≃+ ℤ × B) := by
  classical
  have : IsAddFG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let B := ⨁ i : ι, ZMod (p i ^ e i)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite B := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hn : Nonempty (Fin n) := by
    by_contra! hempty
    have : Finite A := Finite.of_injective f f.injective
    exact not_finite A
  obtain ⟨i⟩ := hn
  let c (j : Fin n) : A →+ ℤ :=
    (FunLike.evalAddMonoidHom (Fin n →₀ ℤ) j).comp
      ((AddMonoidHom.fst _ B).comp f.toAddMonoidHom)
  obtain ⟨b, hb⟩ := f.surjective (Finsupp.single i 1, 0)
  have hb' : c i b = 1 := by change (f b).1 i = 1; rw [hb]; exact Finsupp.single_eq_same
  have hi : c i a ≠ 0 := fun he => one_ne_zero
    (hb'.symm.trans (DFunLike.congr_fun (h _ he) b))
  have hall (j : Fin n) : j = i := by
    by_contra hj
    let g := c j a • c i - c i a • c j
    have hg : g a = 0 := by
      change c j a • c i a - c i a • c j a = 0
      rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_comm, sub_self]
    obtain ⟨x, hx⟩ := f.surjective (Finsupp.single j 1, 0)
    have hx₁ : c i x = 0 := by
      change (f x).1 i = 0
      rw [hx]
      exact Finsupp.single_eq_of_ne (Ne.symm hj)
    have hx₂ : c j x = 1 := by change (f x).1 j = 1; rw [hx]; exact Finsupp.single_eq_same
    have he : c j a • c i x - c i a • c j x = 0 := DFunLike.congr_fun (h g hg) x
    rw [hx₁, hx₂, smul_zero, zsmul_eq_mul, mul_one, zero_sub, neg_eq_zero] at he
    exact hi he
  have : Subsingleton (Fin n) := ⟨fun j k => (hall j).trans (hall k).symm⟩
  exact ⟨B, inferInstance, inferInstance,
    ⟨f.trans ((Finsupp.uniqueAddEquiv i).prodCongr (AddEquiv.refl B))⟩⟩

end ProCGroups.Abelian
