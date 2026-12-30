/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SupersolvableNormal
public import Mathlib.GroupTheory.Complement

/-!
# Maximal subgroups of finite supersolvable groups

After quotienting by the normal core of a maximal subgroup, a normal
subgroup of prime order is a complement. Hence the index is prime.
-/

@[expose] public section

namespace ProCGroups

open Subgroup

variable {G : Type*} [Group G] {A M : Subgroup G}

/-- A subgroup of prime order not contained in a given subgroup
meets it trivially. -/
theorem disjoint_of_prime_card_not_le (hp : Nat.Prime (Nat.card A)) (h : ¬ A ≤ M) :
    Disjoint A M := by
  have : Fact (Nat.Prime (Nat.card A)) := ⟨hp⟩
  rcases (M.subgroupOf A).eq_bot_or_eq_top_of_prime_card with he | he
  · refine disjoint_def.mpr fun {x} hx hm ↦ ?_
    have hy : (⟨x, hx⟩ : A) ∈ M.subgroupOf A := hm
    rw [he, mem_bot] at hy
    exact congrArg Subtype.val hy
  · exact (h fun x hx ↦
      show (⟨x, hx⟩ : A) ∈ M.subgroupOf A from he.symm ▸ mem_top _).elim

/-- In a finite supersolvable group the image of a maximal subgroup
modulo its core has a normal complement of prime order. -/
theorem IsSupersolvable.exists_prime_complement_mod_core [Finite G]
    (hG : IsSupersolvable G) (hm : IsCoatom M) :
    ∃ A : Subgroup (G ⧸ M.normalCore), A.Normal ∧ Nat.Prime (Nat.card A) ∧
      A.IsComplement' (M.map (QuotientGroup.mk' M.normalCore)) := by
  let q := QuotientGroup.mk' M.normalCore
  have hq := QuotientGroup.mk'_surjective M.normalCore
  have hk : q.ker = M.normalCore := QuotientGroup.ker_mk' _
  have hkm := hk.le.trans M.normalCore_le
  have : Nontrivial (G ⧸ M.normalCore) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro ht
    exact hm.1 (top_unique ((QuotientGroup.subgroup_eq_top_of_subsingleton
      M.normalCore ht).ge.trans M.normalCore_le))
  obtain ⟨A, hA, hp⟩ := (hG.of_surjective hq).exists_normal_prime
  have hn : ¬ A ≤ M.map q := by
    intro h
    have hl : A.comap q ≤ M := (comap_mono h).trans (comap_map_eq_self hkm).le
    have hle : A.comap q ≤ q.ker := (normal_le_normalCore.mpr hl).trans hk.ge
    have he := ((A.comap q).map_eq_bot_iff).mpr hle
    rw [map_comap_eq_self_of_surjective hq] at he
    exact hp.ne_one (card_eq_one.mpr he)
  refine ⟨A, hA, hp, isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_of_prime_card_not_le hp hn) ?_⟩
  have hsup : A.comap q ⊔ M = ⊤ := by
    apply hm.2
    apply lt_of_le_not_ge le_sup_right
    intro hle
    have h := map_mono (f := q) (le_trans le_sup_left hle)
    rw [map_comap_eq_self_of_surjective hq] at h
    exact hn h
  have he := congrArg (Subgroup.map q) hsup
  rw [Subgroup.map_sup, map_comap_eq_self_of_surjective hq, map_top_of_surjective q hq] at he
  rw [← Subgroup.normal_mul, he, coe_top]

/-- Every maximal subgroup of a finite supersolvable group has prime index. -/
theorem IsSupersolvable.prime_index [Finite G] (hG : IsSupersolvable G) (hm : IsCoatom M) :
    Nat.Prime M.index := by
  obtain ⟨_, _, hp, hc⟩ := hG.exists_prime_complement_mod_core hm
  have hk := (QuotientGroup.ker_mk' M.normalCore).le.trans M.normalCore_le
  rw [← M.index_map_eq (QuotientGroup.mk'_surjective _) hk, hc.index_eq_card]
  exact hp

end ProCGroups
