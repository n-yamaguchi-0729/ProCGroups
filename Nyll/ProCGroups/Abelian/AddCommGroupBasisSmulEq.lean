/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Nyll.ProCGroups.Abelian.TorsionPresentation
public import Nyll.ProCGroups.Abelian.AddCommGroupMemTorsionBySmulEq
import StacksFrontier.GroupTheory.TorsionOfDivisible

/-! # Lifting bases through the prime-power torsion tower -/

@[expose] public section

open Module Submodule ProCGroups.Abelian

namespace AddCommGroup

variable {M V : Type*} [AddCommGroup M] [AddCommGroup V] {n r : ℕ} [Module (ZMod n) V]

private theorem isFinTorsionBasis_of_basis (P : TorsionPresentation M n V)
    (b : Basis (Fin r) (ZMod n) V) : IsFinTorsionBasis n (fun i ↦ P.ι (b i)) := by
  have hsum (d : Fin r → ℤ) :
      ∑ i, d i • P.ι (b i) = P.ι (∑ i, (d i : ZMod n) • b i) := by
    simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
  constructor
  · intro d
    rw [hsum]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have hz : ∑ i, (d i : ZMod n) • b i = 0 := P.hι (h.trans (map_zero P.ι).symm)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (Fintype.linearIndependent_iff.mp b.linearIndependent _ hz i)
    · have hz (i : Fin r) : (d i : ZMod n) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)
      simp only [hz, zero_smul, Finset.sum_const_zero, map_zero]
  · intro x hx
    obtain ⟨v, hv⟩ := P.exists_eq hx
    choose d hd using fun i : Fin r ↦ ZMod.intCast_surjective (b.repr v i)
    exact ⟨d, by rw [hsum]; simp only [hd, b.sum_repr, hv]⟩

private theorem exists_basis_of_isFinTorsionBasis (P : TorsionPresentation M n V)
    {a : Fin r → M} (h : IsFinTorsionBasis n a) :
    ∃ b : Basis (Fin r) (ZMod n) V, ∀ i, P.ι (b i) = a i := by
  classical
  let E := P.addEquiv.trans h.addEquiv.symm
  let e : V ≃ₗ[ZMod n] (Fin r → ZMod n) :=
    LinearEquiv.ofBijective (E.toAddMonoidHom.toZModLinearMap n) E.bijective
  refine ⟨Basis.ofEquivFun e, fun i ↦ ?_⟩
  rw [congrFun (Basis.coe_ofEquivFun e) i]
  have he : P.addEquiv (e.symm (Pi.single i 1)) = h.addEquiv (Pi.single i 1) := by
    apply h.addEquiv.symm.injective
    rw [h.addEquiv.symm_apply_apply]
    exact e.apply_symm_apply _
  change ((P.addEquiv (e.symm (Pi.single i 1))) : M) = a i
  rw [he]
  change (h.toTorsionBy (Pi.single i 1) : M) = a i
  have hcast : (fun j ↦ ((Pi.single i (1 : ℤ) : Fin r → ℤ) j : ZMod n)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, Int.cast_zero]
  rw [← hcast, h.coe_toTorsionBy_intCast, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_zsmul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_zsmul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem exists_basis_smul_eq_of_card_torsionBy (ℓ : ℕ) [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] (r m : ℕ)
    (hcard : ∀ j ≤ m + 1, Nat.card (torsionBy ℤ M ((ℓ ^ j : ℕ) : ℤ)) = (ℓ ^ j) ^ r)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ m)) V]
    (ι : V →+ M) (hι : Function.Injective ι)
    (hιr : ∀ x : M, x ∈ ι.range ↔ ((ℓ ^ m : ℕ) : ℤ) • x = 0)
    {V' : Type*} [AddCommGroup V'] [Module (ZMod (ℓ ^ (m + 1))) V']
    (ι' : V' →+ M) (hι' : Function.Injective ι')
    (hι'r : ∀ x : M, x ∈ ι'.range ↔ ((ℓ ^ (m + 1) : ℕ) : ℤ) • x = 0)
    (c : Basis (Fin r) (ZMod (ℓ ^ m)) V) :
    ∃ c' : Basis (Fin r) (ZMod (ℓ ^ (m + 1))) V', ∀ i, ι (c i) = ℓ • ι' (c' i) := by
  classical
  have hp : ℓ.Prime := Fact.out
  let P : TorsionPresentation M (ℓ ^ m) V := TorsionPresentation.mk ι hι hιr
  let Q : TorsionPresentation M (ℓ ^ (m + 1)) V' := TorsionPresentation.mk ι' hι' hι'r
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hcard' : Nat.card (torsionBy ℤ M (ℓ : ℤ)) = ℓ ^ r := by
      simpa only [pow_one] using hcard 1 (Nat.le_refl 1)
    obtain ⟨a, ha⟩ := exists_isTorsionBasis_prime hp hcard'
    have ha' : IsFinTorsionBasis (ℓ ^ (0 + 1)) a := by simpa only [zero_add, pow_one] using ha
    obtain ⟨b, _⟩ := exists_basis_of_isFinTorsionBasis Q ha'
    refine ⟨b, fun i ↦ ?_⟩
    have hi : ι (c i) = 0 := by
      simpa only [P, TorsionPresentation.ι_mk, pow_zero, one_nsmul] using P.nsmul_ι (c i)
    have hi' : ℓ • ι' (b i) = 0 := by
      simpa only [Q, TorsionPresentation.ι_mk, zero_add, pow_one] using Q.nsmul_ι (b i)
    exact hi.trans hi'.symm
  · choose a ha using fun i : Fin r ↦
      exists_mem_torsionBy_smul_eq_of_card_torsionBy ℓ r m hcard (ι (c i)) (P.mem_torsionBy (c i))
    have hbase := isFinTorsionBasis_of_basis P c
    have hstep : IsFinTorsionBasis (ℓ ^ (m + 1)) a := by
      rw [pow_succ']
      exact hbase.of_nsmul_eq (pow_ne_zero m hp.ne_zero) (dvd_pow_self ℓ hm.ne') (fun i ↦ (ha i).2)
    obtain ⟨b, hb⟩ := exists_basis_of_isFinTorsionBasis Q hstep
    refine ⟨b, fun i ↦ ?_⟩
    change ι (c i) = ℓ • Q.ι (b i)
    rw [hb i]
    exact (ha i).2.symm

end AddCommGroup
