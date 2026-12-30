/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Index

/-! # Subgroup products from indices -/

@[expose] public section

/-- Equality in the index bound for the intersection of two subgroups implies
that every element is a product of an element of each subgroup. -/
theorem Subgroup.exists_eq_mul_of_index_inf_eq {G : Type*} [Group G] [Finite G]
    (H₁ H₂ : Subgroup G) (h : (H₁ ⊓ H₂).index = H₁.index * H₂.index) (g : G) :
    ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂ := by
  let f : H₁ ⧸ H₂.subgroupOf H₁ → G ⧸ H₂ :=
    Quotient.map' Subtype.val fun _ _ hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    change ((a : G) : G ⧸ H₂) = ((b : G) : G ⧸ H₂) at hab
    apply QuotientGroup.eq.mpr
    change (a : G)⁻¹ * (b : G) ∈ H₂
    exact QuotientGroup.eq.mp hab
  have hindex : H₂.relIndex H₁ * H₁.index = H₂.index * H₁.index := by
    rw [← Subgroup.index_inf, inf_comm H₂ H₁, h, mul_comm H₁.index H₂.index]
  have hcard : Nat.card (G ⧸ H₂) ≤ Nat.card (H₁ ⧸ H₂.subgroupOf H₁) := by
    change H₂.index ≤ H₂.relIndex H₁
    exact (Nat.eq_of_mul_eq_mul_right H₁.index_pos hindex).ge
  have hsurj := (hf.bijective_of_nat_card_le hcard).2
  obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk g)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  change ((a : G) : G ⧸ H₂) = (g : G ⧸ H₂) at hq
  exact ⟨a, a.property, (a : G)⁻¹ * g, QuotientGroup.eq.mp hq,
    (mul_inv_cancel_left (a : G) g).symm⟩
