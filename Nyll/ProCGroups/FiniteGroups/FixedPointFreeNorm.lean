/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Cyclic norms in a fixed-point-free action

For a commuting pair of elements of prime order, multiply the norms
over the lines of slope `i` in the plane over the prime field. Taking
the product in the other order leaves only the contribution at zero.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup Finset

variable {P A : Type*} [Group P] [CommGroup A] (ρ : P →* MulAut A)
  {p : ℕ} [hp : Fact p.Prime]

/-- The norm for a cyclic action has image in the fixed points. -/
theorem cyclic_norm_fixed {a : P} (ha : a ^ p = 1) (x : A) :
    ρ a (∏ i : ZMod p, ρ (a ^ i.val) x) = ∏ i : ZMod p, ρ (a ^ i.val) x := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addLeft (1 : ZMod p))
    (fun i : ZMod p ↦ ρ (a ^ i.val) x))
  refine prod_congr rfl fun i _ ↦ ?_
  change ρ a (ρ (a ^ i.val) x) = ρ (a ^ (1 + i).val) x
  rw [ZMod.val_add, ZMod.val_one, ← pow_eq_pow_mod _ ha, pow_add, pow_one, map_mul]
  rfl

/-- Two commuting elements of order `p` in a fixed-point-free action
on a nontrivial abelian group without `p`-torsion lie on the same line. -/
theorem mem_zpowers_of_fixedPointFree [Nontrivial A]
    (hf : ∀ a : P, a ≠ 1 → ∀ x : A, ρ a x = x → x = 1)
    (ht : ∀ x : A, x ^ p = 1 → x = 1) {a b : P} (ha : a ^ p = 1)
    (hb : b ^ p = 1) (hne : b ≠ 1) (hc : Commute a b) : a ∈ zpowers b := by
  obtain ⟨x, hx⟩ := exists_ne (1 : A)
  have norm (c : P) (hn : c ≠ 1) (h : c ^ p = 1) :
      ∏ j : ZMod p, ρ (c ^ j.val) x = 1 := hf c hn _ (cyclic_norm_fixed ρ h x)
  by_contra he
  let f (i j : ZMod p) := ρ ((a * b ^ i.val) ^ j.val) x
  have hs : ∏ i : ZMod p, ∏ j : ZMod p, f i j = 1 := by
    refine prod_eq_one fun i _ ↦ norm _ ?_ ?_
    · intro hi
      exact he ((eq_inv_of_mul_eq_one_left hi).symm ▸
        (zpowers b).inv_mem (npow_mem_zpowers b i.val))
    · rw [(hc.pow_right _).mul_pow, ha, ← pow_mul, mul_comm, pow_mul, hb, one_pow, one_mul]
  rw [prod_comm, Fintype.prod_eq_single (0 : ZMod p)] at hs
  · apply hx
    apply ht
    simpa only [f, ZMod.val_zero, pow_zero, map_one, MulAut.one_apply,
      prod_const, card_univ, ZMod.card] using hs
  · intro j hj
    calc
      ∏ i : ZMod p, f i j = ∏ i : ZMod p,
          ρ (a ^ j.val) (ρ (b ^ (i * j).val) x) := by
        refine prod_congr rfl fun i _ ↦ ?_
        unfold f
        rw [(hc.pow_right _).mul_pow, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hb,
          map_mul]
        rfl
      _ = ρ (a ^ j.val) (∏ i : ZMod p, ρ (b ^ i.val) x) := by
        rw [← map_prod]
        exact congrArg (ρ (a ^ j.val)) (Equiv.prod_comp (Equiv.mulRight₀ j hj)
          (fun i : ZMod p ↦ ρ (b ^ i.val) x))
      _ = 1 := by rw [norm b hne hb, map_one]

end ProCGroups.FiniteGroups
