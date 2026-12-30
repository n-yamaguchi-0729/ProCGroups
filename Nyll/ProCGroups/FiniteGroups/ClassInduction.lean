/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterPairing
public import Nyll.ProCGroups.GroupTheory.IsolatedSubgroup

/-!
# Induction of class functions

The character pairing satisfies Frobenius reciprocity at the level
of functions. For an isolated subgroup, induction restricts to the
original function away from the identity.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

variable {G : Type*} [Group G] {H : Subgroup G}

open scoped Classical in
/-- Extend a function on a subgroup by zero on the complement. -/
noncomputable def extendByZero (f : H → ℂ) (x : G) :=
  if hx : x ∈ H then f ⟨x, hx⟩ else 0

private theorem extendByZero_apply (f : H → ℂ) (x : H) : extendByZero f x.val = f x := by
  rw [extendByZero, dite_eq_left_of_eq_true (eq_true x.property)]

private theorem extendByZero_eq_zero (f : H → ℂ) {x : G} (hx : x ∉ H) :
    extendByZero f x = 0 := by
  rw [extendByZero, dite_eq_right_of_eq_false (eq_false hx)]

variable [Fintype G]

/-- Sum over conjugates normalized by the order of the subgroup. -/
noncomputable def inducedClass (f : H → ℂ) (x : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ a : G, extendByZero f (MulAut.conj a x)

/-- Induction gives a class function even for an arbitrary input. -/
theorem inducedClass_conj (f : H → ℂ) (x g : G) :
    inducedClass f (g * x * g⁻¹) = inducedClass f x := by
  unfold inducedClass
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro a
  change extendByZero f (MulAut.conj a (MulAut.conj g x)) =
    extendByZero f (MulAut.conj (a * g) x)
  rw [map_mul, MulAut.mul_apply]

/-- Inducing a function vanishing at one gives zero on the kernel set. -/
theorem inducedClass_kernelSet {f : H → ℂ} (hf : f 1 = 0) {x : G}
    (hx : x ∈ frobeniusKernelSet H) : inducedClass f x = 0 := by
  unfold inducedClass
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  by_cases ha : MulAut.conj a x ∈ H
  · rw [hx a ha, map_one]
    exact (extendByZero_apply f 1).trans hf
  exact extendByZero_eq_zero f ha

/-- On an isolated subgroup the induced class function restricts to
the original one when it vanishes at the identity. -/
theorem inducedClass_restrict (h : IsIsolatedSubgroup H) {f : H → ℂ}
    (hf : f 1 = 0) (hc : ∀ x a, f (a * x * a⁻¹) = f x) (x : H) :
    inducedClass f x.val = f x := by
  let : Fintype H := Fintype.ofFinite H
  by_cases he : x = 1
  · subst x
    exact (inducedClass_kernelSet hf (one_mem_frobeniusKernelSet H)).trans hf.symm
  have he' : x.val ≠ 1 := fun hh ↦ he (Subtype.ext hh)
  have hs : ∑ a : G, extendByZero f (MulAut.conj a x.val) = ∑ _a : H, f x := by
    symm
    apply Fintype.sum_of_injective H.subtype H.subtype_injective
    · intro a ha
      exact extendByZero_eq_zero f (fun h' ↦ ha ⟨⟨a, h.conjugator x.property he' h'⟩, rfl⟩)
    · intro a
      exact (hc x a).symm.trans (extendByZero_apply f _).symm
  rw [inducedClass, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

variable [Fintype H]

private theorem sum_conjugate (f : H → ℂ) (ψ : G → ℂ)
    (hc : ∀ x a, ψ (a * x * a⁻¹) = ψ x) (a : G) :
    ∑ x, extendByZero f (MulAut.conj a x) * ψ x⁻¹ = ∑ x : H, f x * ψ x.val⁻¹ := by
  calc
    _ = ∑ y : G, extendByZero f y * ψ y⁻¹ := by
      apply Fintype.sum_equiv (MulAut.conj a).toEquiv
      intro x
      change _ = extendByZero f (MulAut.conj a x) * ψ (MulAut.conj a x)⁻¹
      rw [← map_inv, MulAut.conj_apply a x⁻¹, hc]
    _ = _ := by
      symm
      apply Fintype.sum_of_injective H.subtype H.subtype_injective
      · intro a ha
        rw [extendByZero_eq_zero f (show a ∉ H from fun h ↦ ha ⟨⟨a, h⟩, rfl⟩), zero_mul]
      · intro a
        exact congrArg (· * ψ a.val⁻¹) (extendByZero_apply f a).symm

/-- Frobenius reciprocity for the normalized pairing of class functions. -/
theorem characterPairing.inducedClass (f : H → ℂ) (ψ : G → ℂ)
    (hc : ∀ x a, ψ (a * x * a⁻¹) = ψ x) :
    characterPairing (inducedClass f) ψ = characterPairing f (ψ ∘ H.subtype) := by
  unfold characterPairing FiniteGroups.inducedClass
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_conjugate f ψ hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card]
  rw [mul_left_comm (Nat.card H : ℂ)⁻¹,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

end ProCGroups.FiniteGroups
