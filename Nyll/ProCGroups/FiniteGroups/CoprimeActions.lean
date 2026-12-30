/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CoprimeCocycles
public import Nyll.ProCGroups.FiniteGroups.SolvableFixedPoints

/-!
# Coprime affine actions and invariant cosets
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup MulAction

variable {A N : Type*} [Group A] [Group N] [Finite A]

/-- An affine action of a finite solvable group of coprime order
has a fixed point, with no solvability requirement on its target. -/
theorem exists_fixed_of_solvable_source [Group.IsSolvable A]
    (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    (h : (Nat.card N).Coprime (Nat.card A)) : ∃ z : N, ∀ a : A, ρ a z * b a = z := by
  have hb1 : b 1 = 1 := by
    have he := hb 1 1
    rw [one_mul, map_one, MulAut.one_apply] at he
    exact (mul_right_cancel (he.symm.trans (one_mul _).symm))
  let act : MulAction A N :=
    { smul := fun a x ↦ ρ a x * b a
      one_smul := fun x ↦ by
        change ρ 1 x * b 1 = x
        rw [map_one, MulAut.one_apply, hb1, mul_one]
      mul_smul := fun a c x ↦ by
        change ρ (a * c) x * b (a * c) = ρ a (ρ c x * b c) * b a
        rw [hb, map_mul, MulAut.mul_apply, map_mul, mul_assoc] }
  change (fixedPoints A N).Nonempty
  apply exists_fixed_of_coprime_fixedPoints
  rintro B ⟨x, hx⟩
  let D := ⨅ a : B, (ρ a.val).toMonoidHom.eqLocus (MonoidHom.id N)
  have he (y : N) : y ∈ D ↔ Equiv.mulRight x y ∈ fixedPoints B N := by
    rw [mem_iInf]
    change (∀ a : B, ρ a.val y = y) ↔ ∀ a : B, ρ a.val (y * x) * b a.val = y * x
    exact forall_congr' fun a ↦ by
      rw [map_mul, mul_assoc, show ρ a.val x * b a.val = x from hx a, mul_left_inj]
  have hc : Nat.card D = Nat.card (fixedPoints B N) :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight x) he)
  rw [← hc]
  exact h.symm.coprime_dvd_right D.card_subgroup_dvd_card

/-- A coprime action has trivial nonabelian first cohomology
when the acting group or the coefficient group is solvable. -/
theorem exists_fixed_of_coprime [Finite N] (ρ : A →* MulAut N) (b : A → N)
    (hb : ∀ a c : A, b (a * c) = ρ a (b c) * b a)
    (h : (Nat.card N).Coprime (Nat.card A))
    (hs : Group.IsSolvable N ∨ Group.IsSolvable A) :
    ∃ z : N, ∀ a : A, ρ a z * b a = z := by
  rcases hs with hs | hs
  · exact exists_fixed_of_solvable_target ρ b hb h
  · exact exists_fixed_of_solvable_source ρ b hb h

variable {G : Type*} [Group G] {H L : Subgroup G}

/-- If a group of coprime order stabilizes a right coset by conjugation,
the coset contains a fixed point, assuming solvability on either side. -/
theorem exists_fixed_coset [Finite H] [Finite L] (hn : H ≤ normalizer (L : Set G))
    (k : G) (hk : ∀ a ∈ H, a * k * a⁻¹ * k⁻¹ ∈ L)
    (h : (Nat.card L).Coprime (Nat.card H))
    (hs : Group.IsSolvable L ∨ Group.IsSolvable H) :
    ∃ x ∈ L, x * k ∈ centralizer (H : Set G) := by
  let ρ := L.normalizerMonoidHom.comp (inclusion hn)
  let b (a : H) : L := ⟨_, hk a.val a.property⟩
  have hb (a c : H) : b (a * c) = ρ a (b c) * b a := by
    apply Subtype.ext
    change (a.val * c.val) * k * (a.val * c.val)⁻¹ * k⁻¹ =
      a.val * (c.val * k * c.val⁻¹ * k⁻¹) * a.val⁻¹ * (a.val * k * a.val⁻¹ * k⁻¹)
    rw [mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨z, hz⟩ := exists_fixed_of_coprime ρ b hb h hs
  refine ⟨z.val, z.property, mem_centralizer_iff.mpr fun a ha ↦ ?_⟩
  have he : a * z.val * a⁻¹ * (a * k * a⁻¹ * k⁻¹) = z.val :=
    congrArg Subtype.val (hz ⟨a, ha⟩)
  simp only [mul_assoc, inv_mul_cancel_left] at he
  apply mul_inv_eq_iff_eq_mul.mp
  apply mul_inv_eq_iff_eq_mul.mp
  simpa only [mul_assoc] using he

end ProCGroups.FiniteGroups
