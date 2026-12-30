/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusPrimeSubgroups

/-!
# Normalizers in the Frobenius kernel

Let a nontrivial subgroup of the Frobenius kernel have a normalizer
mapping onto the complement. The image in the complement of each
element of that normalizer is determined by its action on any one
nonidentity element of the subgroup.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} {S : Subgroup G}

/-- The quotient map restricted to a normalizer, with equality in
the quotient detected by coincidence at one nonidentity element. -/
theorem exists_normalizer_quotient (h : IsIsolatedSubgroup H) (hs : S ≤ h.kernel)
    (ht : normalizer (S : Set G) ⊔ h.kernel = ⊤) :
    ∃ q : normalizer (S : Set G) →* H, Function.Surjective q ∧
      ∀ g t (x : S), x ≠ 1 → S.normalizerMonoidHom g x = S.normalizerMonoidHom t x →
        q g = q t := by
  let N := normalizer (S : Set G)
  let e := h.kernel_isComplement.symm.QuotientMulEquiv
  let π := QuotientGroup.mk' h.kernel
  let q := e.toMonoidHom.comp (π.comp N.subtype)
  refine ⟨q, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective h.kernel z
    obtain ⟨g, hg, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
      (show a ∈ N ⊔ h.kernel from ht.symm ▸ mem_top a)
    refine ⟨⟨g, hg⟩, congrArg e ?_⟩
    change π g = π (g * k)
    rw [map_mul, show π k = 1 from (QuotientGroup.eq_one_iff k).mpr hk, mul_one]
  · intro g t x hx he
    have hfix : S.normalizerMonoidHom (t⁻¹ * g) x = x := by
      rw [map_mul, MulAut.mul_apply, he, map_inv, MulAut.inv_apply_self]
    let a : G := (t⁻¹ * g).val
    have hc : a * x.val * a⁻¹ = x.val := congrArg Subtype.val hfix
    have ha : a ∈ h.kernel := by
      apply h.centralizer_le (K := h.kernel) rfl (hs x.property)
        (fun h1 ↦ hx (Subtype.ext h1))
      apply mem_centralizer_iff.mpr
      rintro _ rfl
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm
    exact congrArg e (QuotientGroup.eq.mpr (show t.val⁻¹ * g.val ∈ h.kernel from ha)).symm

/-- If a nontrivial cyclic subgroup of the Frobenius kernel has a
normalizer supplementing the kernel, the complement is cyclic. -/
theorem isCyclic_of_cyclic_normalized [IsCyclic S]
    (h : IsIsolatedSubgroup H) (hs : S ≤ h.kernel) (hb : S ≠ ⊥)
    (ht : normalizer (S : Set G) ⊔ h.kernel = ⊤) : IsCyclic H := by
  obtain ⟨q, hq, he⟩ := h.exists_normalizer_quotient hs ht
  obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp hb
  have : IsMulCommutative H := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨g, rfl⟩ := hq a
    obtain ⟨t, rfl⟩ := hq b
    rw [← map_mul, ← map_mul]
    refine he _ _ x hx (congrArg (fun u : MulAut S ↦ u x) ?_)
    apply (IsCyclic.mulAutMulEquiv S).injective
    rw [map_mul, map_mul, map_mul, map_mul, mul_comm]
  exact h.isCyclic_of_commutative (MonoidHom.id H) Function.injective_id

end ProCGroups.IsIsolatedSubgroup
