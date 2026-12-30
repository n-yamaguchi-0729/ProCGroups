/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Hall
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Permuting families of subgroups

The product of two permuting subgroups realizes their join. Orbit-stabilizer
bounds the prime divisors of its order. In a finite group the same prime
support bound extends to the join of an arbitrary permuting family.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G} {I : Type*} {σ : Set ℕ}

/-- Permuting subgroups have their set product as their join. -/
theorem coe_sup_of_permute (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  let L : Subgroup G := {
    carrier := (H : Set G) * (K : Set G)
    one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      obtain ⟨x, hx, y, hy, he⟩ := (show b * c ∈ (H : Set G) * (K : Set G) from
        h.symm ▸ (show b * c ∈ (K : Set G) * (H : Set G) from ⟨b, hb, c, hc, rfl⟩))
      exact ⟨a * x, H.mul_mem ha hx, y * d, K.mul_mem hy hd, by
        change x * y = b * c at he
        change a * x * (y * d) = a * b * (c * d)
        rw [mul_assoc a, ← mul_assoc x, he, mul_assoc b, mul_assoc a]⟩
    inv_mem' := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [h, mul_inv_rev]
      exact ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩ }
  refine Set.Subset.antisymm (show H ⊔ K ≤ L from sup_le ?_ ?_) ?_
  · exact fun x hx ↦ ⟨x, hx, 1, K.one_mem, mul_one _⟩
  · exact fun x hx ↦ ⟨1, H.one_mem, x, hx, one_mul _⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (H ⊔ K : Subgroup G).mul_mem ((show H ≤ H ⊔ K from le_sup_left) ha)
      ((show K ≤ H ⊔ K from le_sup_right) hb)

/-- A product of subgroups has size dividing the product of the two
orders, by the orbit of the identity coset. -/
theorem card_set_mul_dvd (H K : Subgroup G) :
    Nat.card ((H : Set G) * (K : Set G)) ∣ Nat.card H * Nat.card K := by
  let x : G ⧸ K := QuotientGroup.mk 1
  have he : ((H : Set G).image (↑) : Set (G ⧸ K)) = orbit H x := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      change (QuotientGroup.mk (a * 1) : G ⧸ K) = _
      rw [mul_one]
    · rintro ⟨a, rfl⟩
      refine ⟨a.val, a.property, ?_⟩
      change _ = (QuotientGroup.mk (a.val * 1) : G ⧸ K)
      rw [mul_one]
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, he, mul_comm (Nat.card H)]
  apply Nat.mul_dvd_mul_left
  exact ⟨Nat.card (stabilizer H x), (Nat.card_congr
    (orbitProdStabilizerEquivGroup H x)).symm.trans (Nat.card_prod _ _)⟩

/-- A finite join of permuting σ-subgroups is a σ-subgroup. -/
theorem isSigmaNumber_card_sup_of_permute (hH : IsSigmaNumber σ (Nat.card H))
    (hK : IsSigmaNumber σ (Nat.card K))
    (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    IsSigmaNumber σ (Nat.card (H ⊔ K : Subgroup G)) := by
  change IsSigmaNumber σ (Nat.card ((H ⊔ K : Subgroup G) : Set G))
  rw [coe_sup_of_permute h]
  exact (hH.mul hK).of_dvd (card_set_mul_dvd H K)

/-- A possibly infinite family of pairwise permuting σ-subgroups of
a finite group generates a σ-subgroup. -/
theorem isSigmaNumber_card_iSup_of_permute [Finite G] (S : I → Subgroup G)
    (hs : ∀ i, IsSigmaNumber σ (Nat.card (S i)))
    (hp : ∀ i j, (S i : Set G) * (S j : Set G) = (S j : Set G) * (S i : Set G)) :
    IsSigmaNumber σ (Nat.card (⨆ i, S i : Subgroup G)) := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  choose f hf using fun H : Set.range S ↦ H.property
  let T (s : Finset I) := ⨆ i ∈ s, S i
  let s := (Set.finite_range f).toFinset
  have he : (⨆ i, S i) ≤ T s := by
    refine iSup_le fun i ↦ ?_
    let a : Set.range S := ⟨S i, i, rfl⟩
    have hm : f a ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨a, rfl⟩
    exact (show S i = S (f a) from (hf a).symm).trans_le
      (le_iSup₂_of_le (f a) hm le_rfl)
  apply IsSigmaNumber.of_dvd _ (Subgroup.card_dvd_of_le he)
  suffices ∀ t, IsSigmaNumber σ (Nat.card (T t)) ∧
      ∀ j, (S j : Set G) * (T t : Set G) = (T t : Set G) * (S j : Set G) from (this s).1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have hb : T ∅ = ⊥ := by simp only [T, Finset.notMem_empty, iSup_of_empty, iSup_bot]
    rw [hb, Subgroup.card_bot]
    refine ⟨fun p hp _ hd ↦ hp.ne_one (Nat.dvd_one.mp hd), fun j ↦ ?_⟩
    change (S j : Set G) * 1 = 1 * (S j : Set G)
    rw [mul_one, one_mul]
  | @insert i t _ ih =>
    have ht : T (insert i t) = S i ⊔ T t := Finset.iSup_insert i t S
    rw [ht]
    refine ⟨isSigmaNumber_card_sup_of_permute (hs i) ih.1 (ih.2 i), fun j ↦ ?_⟩
    rw [coe_sup_of_permute (ih.2 i), ← mul_assoc, hp j i, mul_assoc, ih.2 j, mul_assoc]

end ProCGroups
