/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacteristicPrimeSubgroup
public import Nyll.ProCGroups.GroupTheory.Conjugation

/-!
# Coprime actions with a solvable target

A possibly nonabelian crossed homomorphism is principal. We use the
convention that multiplication of the translation term is on the right,
so the conclusion is a fixed point of the affine action.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup
open scoped IsMulCommutative

universe u v

variable {A : Type u} [Group A] [Finite A] {N : Type v} [Group N]

/-- A coprime affine action on an abelian group has a fixed point,
obtained by taking the mean of the orbit of the identity. -/
theorem exists_fixed_of_commutative [IsMulCommutative N] (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    (h : (Nat.card N).Coprime (Nat.card A)) : ∃ z : N, ∀ a : A, ρ a z * b a = z := by
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨z, hz⟩ := h.pow_left_bijective.surjective (∏ a, b a)
  change z ^ Nat.card A = ∏ a, b a at hz
  refine ⟨z, fun a ↦ h.pow_left_bijective.injective ?_⟩
  rw [mul_pow, ← map_pow, hz, map_prod, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Fintype.prod_equiv (Equiv.mulLeft a) _ b fun c ↦ (hb a c).symm

/-- Restricting to a characteristic abelian subgroup corrects
a fixed point modulo that subgroup to an actual fixed point. -/
theorem exists_fixed_of_fixed_mod (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    {D : Subgroup N} [D.Characteristic] [IsMulCommutative D]
    (h : (Nat.card D).Coprime (Nat.card A)) (x : N)
    (hx : ∀ a : A, ρ a x * b a * x⁻¹ ∈ D) :
    ∃ z : N, ∀ a : A, ρ a z * b a = z := by
  let φ := (MulAut.characteristic D).comp ρ
  let d (a : A) : D := ⟨_, hx a⟩
  have hd (a c : A) : d (a * c) = φ a (d c) * d a := by
    apply Subtype.ext
    change ρ (a * c) x * b (a * c) * x⁻¹ =
      ρ a (ρ c x * b c * x⁻¹) * (ρ a x * b a * x⁻¹)
    rw [hb, map_mul, MulAut.mul_apply, map_mul, map_mul, map_inv]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨z, hz⟩ := exists_fixed_of_commutative φ d hd h
  refine ⟨z.val * x, fun a ↦ ?_⟩
  have he : ρ a z.val * (ρ a x * b a * x⁻¹) = z.val := congrArg Subtype.val (hz a)
  rw [map_mul, mul_assoc]
  exact mul_inv_eq_iff_eq_mul.mp ((mul_assoc _ _ _).trans he)

private theorem exists_fixed_aux (n : ℕ) (N : Type v) [Group N] [Finite N]
    [Group.IsSolvable N] (hn : Nat.card N = n) (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    (h : (Nat.card N).Coprime (Nat.card A)) : ∃ z : N, ∀ a : A, ρ a z * b a = z := by
  induction n using Nat.strongRecOn generalizing N with
  | ind n ih =>
    cases subsingleton_or_nontrivial N with
    | inl hs => exact ⟨1, fun a ↦ Subsingleton.elim _ _⟩
    | inr ht =>
      obtain ⟨D, hd, hdc, hda⟩ := exists_characteristic_abelian N
      have hlt : Nat.card (N ⧸ D) < n := by
        rw [← hn, ← D.index_eq_card, ← D.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (D.one_lt_card_iff_ne_bot.mpr hd)
      let q := QuotientGroup.mk' D
      let φ : A →* MulAut (N ⧸ D) :=
        { toFun := fun a ↦ Subgroup.Characteristic.quotientMulEquiv hdc (ρ a)
          map_one' := by
            ext y
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D y
            change q (ρ 1 x) = q x
            rw [map_one, MulAut.one_apply]
          map_mul' := by
            intro a c
            ext y
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D y
            change q (ρ (a * c) x) = q (ρ a (ρ c x))
            rw [map_mul, MulAut.mul_apply] }
      have hq (a c : A) : q (b (a * c)) = φ a (q (b c)) * q (b a) := by
        rw [hb, map_mul]
        rfl
      have hdvd : Nat.card (N ⧸ D) ∣ Nat.card N := D.index_dvd_card
      obtain ⟨y, hy⟩ := ih _ hlt _ rfl φ (q ∘ b) hq (h.coprime_dvd_left hdvd)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D y
      refine exists_fixed_of_fixed_mod ρ b hb (h.coprime_dvd_left D.card_subgroup_dvd_card) x ?_
      intro a
      apply (QuotientGroup.eq_one_iff _).mp
      change q _ = 1
      rw [map_mul, map_mul, map_inv, show q (ρ a x) * q (b a) = q x from hy a, mul_inv_cancel]

/-- Every coprime action on a finite solvable group has trivial
nonabelian first cohomology. -/
theorem exists_fixed_of_solvable_target [Finite N] [Group.IsSolvable N]
    (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    (h : (Nat.card N).Coprime (Nat.card A)) : ∃ z : N, ∀ a : A, ρ a z * b a = z :=
  exists_fixed_aux _ _ rfl ρ b hb h

end ProCGroups.FiniteGroups
