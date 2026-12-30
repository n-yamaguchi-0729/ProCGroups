/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Malnormal subgroups

Intersection with any conjugate by an element outside the subgroup
is trivial. The nontriviality conditions on the normalizer and
centralizer consequences are recorded explicitly.
-/

@[expose] public section

namespace ProCGroups

open Subgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- A subgroup meets each of its conjugates by outside elements
only in the identity. -/
def IsMalnormal (H : Subgroup G) : Prop :=
  ∀ x ∉ H, H ⊓ H.map (MulAut.conj x).toMonoidHom = ⊥

namespace IsMalnormal

/-- Test malnormality using a single equation between products. -/
theorem of_equation (h : ∀ x ∉ H, ∀ a ∈ H, ∀ b ∈ H, a * x = x * b → a = 1) :
    IsMalnormal H := by
  intro x hx
  apply bot_unique
  rintro a ⟨ha, b, hb, he⟩
  change x * b * x⁻¹ = a at he
  exact mem_bot.mpr (h x hx a ha b hb (mul_inv_eq_iff_eq_mul.mp he).symm)

/-- A nonidentity element of a malnormal subgroup can only be
conjugated back into the subgroup by its own elements. -/
theorem mem_of_conj_mem (h : IsMalnormal H) {a x : G} (ha : a ∈ H) (hne : a ≠ 1)
    (he : x * a * x⁻¹ ∈ H) : x ∈ H := by
  by_contra hx
  have hm : MulAut.conj x a ∈ H ⊓ H.map (MulAut.conj x).toMonoidHom :=
    ⟨he, a, ha, rfl⟩
  exact hne ((MulAut.conj x).injective
    ((mem_bot.mp ((h x hx).le hm)).trans (map_one _).symm))

/-- The normalizer of any nontrivial subgroup is contained in
the malnormal overgroup. -/
theorem normalizer_le (h : IsMalnormal H) (hk : K ≠ ⊥) (hl : K ≤ H) :
    normalizer (K : Set G) ≤ H := by
  obtain ⟨a, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
  intro x hx
  exact h.mem_of_conj_mem (hl a.property) (fun he ↦ hne (Subtype.ext he))
    (hl ((mem_normalizer_iff.mp hx a.val).mp a.property))

/-- A nontrivial malnormal subgroup is self-normalizing. -/
theorem normalizer_eq (h : IsMalnormal H) (hne : H ≠ ⊥) :
    normalizer (H : Set G) = H :=
  le_antisymm (h.normalizer_le hne le_rfl) le_normalizer

/-- Centralizers of nonidentity elements stay inside a malnormal subgroup. -/
theorem centralizer_le (h : IsMalnormal H) {a : G} (ha : a ∈ H) (hne : a ≠ 1) :
    centralizer ({a} : Set G) ≤ H := by
  intro x hx
  apply h.mem_of_conj_mem ha hne
  rw [← mem_centralizer_iff.mp hx a rfl, mul_inv_cancel_right]
  exact ha

/-- The ambient centralizer of a nonidentity element of a malnormal
subgroup equals the image of its centralizer inside the subgroup. -/
theorem centralizer_eq (h : IsMalnormal H) (a : H) (hne : a ≠ 1) :
    centralizer ({a.val} : Set G) = (centralizer ({a} : Set H)).map H.subtype := by
  have he : a.val ≠ 1 := fun e ↦ hne (Subtype.ext e)
  apply le_antisymm
  · intro x hx
    refine ⟨⟨x, h.centralizer_le a.property he hx⟩, mem_centralizer_iff.mpr ?_, rfl⟩
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst c
    exact Subtype.ext (mem_centralizer_iff.mp hx a.val rfl)
  · rintro _ ⟨x, hx, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    exact congrArg Subtype.val (mem_centralizer_iff.mp hx a rfl)

end IsMalnormal

end ProCGroups
