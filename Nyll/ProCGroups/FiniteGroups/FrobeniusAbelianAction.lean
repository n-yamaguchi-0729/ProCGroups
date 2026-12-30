/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusNormalizer
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelCriterion

/-!
# A fixed-point-free action on an abelian group

For any Sylow subgroup in the kernel the normalizer maps onto the
complement. Split this map by Schur–Zassenhaus and restrict the induced
action to the center of the Sylow subgroup.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup FiniteGroups

universe u

variable {G : Type u} [Group G] [Finite G] {H S : Subgroup G}

/-- The complement has a fixed-point-free action on each subgroup of
the kernel whose normalizer supplements the kernel. -/
theorem exists_action_of_normalizer (h : IsIsolatedSubgroup H) (hs : S ≤ h.kernel)
    (ht : normalizer (S : Set G) ⊔ h.kernel = ⊤) :
    ∃ ρ : H →* MulAut S, ∀ a, a ≠ 1 → ∀ x : S, ρ a x = x → x = 1 := by
  let N := normalizer (S : Set G)
  obtain ⟨q, hq, he⟩ := h.exists_normalizer_quotient hs ht
  have hd : Nat.card q.ker ∣ Nat.card h.kernel := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := H))
    rw [card_ker_mul_card_of_surjective hq, h.kernel_isComplement.card_mul_card]
    exact N.card_subgroup_dvd_card
  have hc : (Nat.card q.ker).Coprime q.ker.index := by
    rw [index_ker, q.range_eq_top_of_surjective hq, card_top]
    have hc' := h.coprime.symm
    rw [h.kernel_isComplement.index_eq_card] at hc'
    exact Nat.Coprime.of_dvd_left hd hc'
  obtain ⟨C, hC⟩ := exists_right_complement'_of_coprime hc
  let e := (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.trans
    hC.symm.QuotientMulEquiv
  let j := C.subtype.comp e.toMonoidHom
  refine ⟨S.normalizerMonoidHom.comp j, fun a ha x hx ↦ ?_⟩
  by_contra hn
  have hu : q (j a) = q 1 := he _ _ x hn (by rw [map_one, MulAut.one_apply]; exact hx)
  have hu' : j a ∈ q.ker := hu.trans (map_one _)
  have h₁ := disjoint_def.mp hC.disjoint hu' (e a).property
  exact ha (e.injective ((show e a = 1 from Subtype.ext h₁).trans (map_one _).symm))

/-- Every finite Frobenius complement acts fixed-point-freely on a
nontrivial finite abelian group of coprime order. -/
theorem exists_coprime_abelian_action (h : IsIsolatedSubgroup H) :
    ∃ (B : Type u) (_ : CommGroup B), Finite B ∧ Nontrivial B ∧
      (Nat.card H).Coprime (Nat.card B) ∧
      ∃ ρ : H →* MulAut B, ∀ a, a ≠ 1 → ∀ x : B, ρ a x = x → x = 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (mt card_eq_one.mp h.isFiniteFrobeniusKernel.ne_bot)
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p h.kernel := default
  let S := P.toSubgroup.map h.kernel.subtype
  have hs : S ≤ h.kernel := Subgroup.map_subtype_le P.toSubgroup
  have hb : S ≠ ⊥ := (map_eq_bot_iff_of_injective _ h.kernel.subtype_injective).not.mpr
    (P.ne_bot_of_dvd_card hd)
  have : Nontrivial S := S.nontrivial_iff_ne_bot.mpr hb
  have hpS : IsPGroup p S := P.isPGroup.map h.kernel.subtype
  obtain ⟨ρ, hρ⟩ := h.exists_action_of_normalizer hs P.normalizer_sup_eq_top
  let : CommGroup (center S) :=
    { mul_comm := fun x y ↦ Subtype.ext (mem_center_iff.mp y.property x.val) }
  refine ⟨center S, inferInstance, inferInstance, hpS.center_nontrivial, ?_,
    restrictAction ρ (center S) (fun a ↦ characteristic_iff_map_eq.mp centerCharacteristic (ρ a)),
    fun g hg x hx ↦ Subtype.ext (hρ g hg _ (congrArg Subtype.val hx))⟩
  have hc := h.coprime
  rw [h.kernel_isComplement.index_eq_card] at hc
  exact Nat.Coprime.of_dvd_right
    ((center S).card_subgroup_dvd_card.trans (card_dvd_of_le hs)) hc

end ProCGroups.IsIsolatedSubgroup
