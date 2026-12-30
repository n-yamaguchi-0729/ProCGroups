/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelCriterion
public import Mathlib.GroupTheory.FixedPointFree

/-!
# A Frobenius group cannot act freely off the identity on an abelian group

Multiply the norms over all conjugates of the complement, indexed by
the kernel. Interchanging the two products leaves only a power with
exponent the order of the kernel.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup _root_.MonoidHom Finset

variable {G B : Type*} [Group G] [CommGroup B] (ρ : G →* MulAut B)

/-- A norm over any nontrivial subgroup vanishes in a fixed-point-free
action on an abelian group. -/
theorem subgroup_norm_eq_one (hf : ∀ g, g ≠ 1 → ∀ x : B, ρ g x = x → x = 1)
    {A : Subgroup G} [Fintype A] (ha : A ≠ ⊥) (x : B) : ∏ a : A, ρ a.val x = 1 := by
  obtain ⟨t, ht⟩ := ne_bot_iff_exists_ne_one.mp ha
  apply hf t.val (fun he ↦ ht (Subtype.ext he))
  rw [map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft t) (fun a : A ↦ ρ a.val x))
  exact prod_congr rfl fun a _ ↦ (congrArg (fun e : MulAut B ↦ e x)
    (map_mul ρ t.val a.val)).symm

variable [Finite G] {H : Subgroup G}

private theorem norm_over_conjugates (h : IsIsolatedSubgroup H)
    [Fintype h.kernel] (hf : ∀ g, g ≠ 1 → ∀ x : B, ρ g x = x → x = 1)
    (x : B) {c : G} (hc : c ∈ H) (hne : c ≠ 1) :
    ∏ a : h.kernel, ρ (a.val * c * a.val⁻¹) x = 1 := by
  let φ : MulAut h.kernel := MulAut.conjNormal c
  have hφ : FixedPointFree φ := fun z he ↦ Subtype.ext
    (h.fixedPointFree h.disjoint_kernel _ hc hne _ z.property
      (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)))
  let e := Equiv.ofBijective (commutatorMap φ)
    ⟨hφ.commutatorMap_injective, hφ.commutatorMap_surjective⟩
  refine Eq.trans ?_ ((Equiv.prod_comp e (fun a : h.kernel ↦ ρ a.val (ρ c x))).trans
    (subgroup_norm_eq_one ρ hf h.isFiniteFrobeniusKernel.ne_bot (ρ c x)))
  apply prod_congr rfl
  intro a _
  change ρ (a.val * c * a.val⁻¹) x = ρ (a.val / (c * a.val * c⁻¹)) (ρ c x)
  rw [← MulAut.mul_apply, ← map_mul, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_rev,
    ← mul_assoc, ← mul_assoc, mul_assoc _ c⁻¹, inv_mul_cancel, mul_one]

/-- A fixed-point-free action of a Frobenius group on an abelian group
forces every element to be killed by the kernel order. -/
theorem pow_card_kernel_eq_one (h : IsIsolatedSubgroup H)
    (hf : ∀ g, g ≠ 1 → ∀ x : B, ρ g x = x → x = 1) (x : B) : x ^ Nat.card h.kernel = 1 := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype h.kernel := Fintype.ofFinite h.kernel
  have he : ∏ a : h.kernel, ∏ c : H, ρ (a.val * c.val * a.val⁻¹) x = 1 := by
    refine prod_eq_one fun a _ ↦ ?_
    have hn := congrArg (ρ a.val)
      (subgroup_norm_eq_one ρ hf h.ne_bot (ρ a.val⁻¹ x))
    rw [map_prod, map_one] at hn
    refine Eq.trans (prod_congr rfl fun c _ ↦ ?_) hn
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  rw [prod_comm, Fintype.prod_eq_single (1 : H)] at he
  · simpa only [Subgroup.coe_one, mul_one, mul_inv_cancel, map_one, MulAut.one_apply,
      prod_const, card_univ, Fintype.card_eq_nat_card] using he
  · exact fun c hc ↦ norm_over_conjugates ρ h hf x c.property (fun he ↦ hc (Subtype.ext he))

end ProCGroups.FiniteGroups
