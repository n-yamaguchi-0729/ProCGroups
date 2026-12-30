/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusQuotientSylow
public import Nyll.ProCGroups.FiniteGroups.FrobeniusNormalizer

/-!
# Central involutions of a Sylow subgroup in the Frobenius kernel

A cyclic subgroup of index at most two bounds the elementary abelian
central 2-torsion by four. A nonidentity element of that torsion has
at least as many distinct images as the order of the complement.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup FiniteGroups

variable {P G : Type*} [Group P] [Group G]

/-- The subgroup of central elements of order dividing two. -/
def centralTwoTorsion (P : Type*) [Group P] : Subgroup P where
  carrier := {x | x ∈ center P ∧ x ^ 2 = 1}
  one_mem' := ⟨one_mem _, one_pow _⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [(show Commute x y from mem_center_iff.mp hy.1 x).mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

/-- Automorphisms preserve central 2-torsion. -/
theorem mem_centralTwoTorsion_of_mulAut (f : MulAut P) {x : P}
    (hx : x ∈ centralTwoTorsion P) : f x ∈ centralTwoTorsion P := by
  refine ⟨?_, by rw [← map_pow, hx.2, map_one]⟩
  exact (show x ∈ (center P).comap f.toMonoidHom from
    (Subgroup.centerCharacteristic.fixed f).symm ▸ hx.1)

variable [Finite G] {H S : Subgroup G}

/-- If a nontrivial 2-subgroup of the kernel has a cyclic subgroup
of index at most two and its normalizer supplements the kernel, the
Frobenius complement has order at most three. -/
theorem IsIsolatedSubgroup.card_le_three_of_normalized_two_group
    (h : IsIsolatedSubgroup H) (hs : S ≤ h.kernel) (hb : S ≠ ⊥) (hp : IsPGroup 2 S)
    (ht : normalizer (S : Set G) ⊔ h.kernel = ⊤)
    {A : Subgroup S} [A.Normal] [IsCyclic A] (hi : A.index ≤ 2) : Nat.card H ≤ 3 := by
  have : Nontrivial S := S.nontrivial_iff_ne_bot.mpr hb
  have : Nontrivial (center S) := hp.center_nontrivial
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2
    ((hp.to_subgroup (center S)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨hx₂, hx'⟩ := orderOf_eq_prime_iff.mp hx
  have hn : x.val ≠ 1 := fun he ↦ hx' (Subtype.ext he)
  have hx₀ : x.val ∈ centralTwoTorsion S := ⟨x.property, congrArg Subtype.val hx₂⟩
  obtain ⟨q, hq, he⟩ := h.exists_normalizer_quotient hs ht
  choose f hf using hq
  let ψ (y : H) : centralTwoTorsion S := ⟨_, mem_centralTwoTorsion_of_mulAut
    (S.normalizerMonoidHom (f y)) hx₀⟩
  have hi' : Function.Injective ψ := fun a b h' ↦ (hf a).symm.trans
    ((he _ _ x.val hn (congrArg Subtype.val h')).trans (hf b))
  have he' : (1 : centralTwoTorsion S) ∉ Set.range ψ := by
    rintro ⟨y, hy⟩
    exact hn ((S.normalizerMonoidHom (f y)).injective
      ((congrArg Subtype.val hy).trans (map_one _).symm))
  let : Fintype H := Fintype.ofFinite H
  let : Fintype (centralTwoTorsion S) := Fintype.ofFinite _
  have hlt : Nat.card H < Nat.card (centralTwoTorsion S) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem ψ hi' he'
  exact Nat.le_of_lt_succ (hlt.trans_le
    (card_le_four_of_exponent_two hi (T := centralTwoTorsion S) (fun _ ht' ↦ ht'.2)))

end ProCGroups
