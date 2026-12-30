/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.IsolatedHall
public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernel

/-!
# Counting fixed cosets of a candidate Frobenius complement

Burnside's orbit-counting lemma on the coset space forces every
nonidentity element outside the kernel set to fix exactly one coset
whenever the kernel set is a subgroup.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup MulAction Finset

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- A coset is fixed exactly when conjugation by the inverse of its
representative takes the acting element into the subgroup. -/
theorem fixed_coset_iff {a x : G} :
    (QuotientGroup.mk a : G ⧸ H) ∈ fixedBy (G ⧸ H) x ↔ a⁻¹ * x * a ∈ H := by
  rw [mem_fixedBy, eq_comm]
  change (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk (x * a) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

variable [Finite G]

private theorem coset_burnside [Fintype G] (H : Subgroup G) :
    ∑ x : G, Nat.card (fixedBy (G ⧸ H) x) = Nat.card G := by
  let (x : G) : Fintype (fixedBy (G ⧸ H) x) := Fintype.ofFinite _
  obtain ⟨h⟩ := (pretransitive_iff_unique_quotient_of_nonempty G (G ⧸ H)).mp inferInstance
  let : Fintype (orbitRel.Quotient G (G ⧸ H)) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Fintype.card_unique, one_mul]

/-- Burnside's count gives the cardinality of the kernel subgroup
and the exact number of fixed cosets outside it. -/
theorem kernelSet_coset_count (he : (K : Set G) = frobeniusKernelSet H) :
    K.IsComplement' H ∧ ∀ x ∉ K, Nat.card (fixedBy (G ⧸ H) x) = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hd : Disjoint K H := disjoint_def.mpr fun hx hy ↦
    eq_one_of_mem_frobeniusKernelSet (he ▸ (show _ ∈ (K : Set G) from hx)) hy
  have hle : Nat.card K ≤ H.index := by
    rw [index_eq_card]
    apply Nat.card_le_card_of_injective (fun x : K ↦ QuotientGroup.mk x.val)
    exact fun a b hab ↦ Subtype.ext (inv_mul_eq_one.mp
      (disjoint_def.mp hd (K.mul_mem (K.inv_mem a.property) b.property)
        (QuotientGroup.eq.mp hab)))
  let f (x : G) := (if 1 = x then H.index else 0) + 1
  let g (x : G) := Nat.card (fixedBy (G ⧸ H) x) + if x ∈ K then 1 else 0
  have hfg : ∀ x ∈ (univ : Finset G), f x ≤ g x := by
    intro x _
    unfold f g
    by_cases hx : 1 = x
    · subst x
      have ht : fixedBy (G ⧸ H) (1 : G) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y ↦ mem_fixedBy.mpr (one_smul G y)
      rw [ite_eq_left rfl, ite_eq_left K.one_mem, ht, Nat.card_univ, index_eq_card]
    rw [ite_eq_right hx, zero_add]
    by_cases hk : x ∈ K
    · rw [ite_eq_left hk]
      exact Nat.le_add_left _ _
    rw [ite_eq_right hk, add_zero]
    have hn : ¬ ∀ a, a * x * a⁻¹ ∈ H → x = 1 :=
      fun h ↦ hk (show x ∈ (K : Set G) from he.symm ▸ h)
    obtain ⟨a, ha⟩ := not_forall.mp hn
    have hm := of_not_not fun he' ↦ ha (fun h ↦ (he' h).elim)
    have : Nonempty (fixedBy (G ⧸ H) x) := ⟨⟨QuotientGroup.mk a⁻¹,
      fixed_coset_iff.mpr (by rwa [inv_inv])⟩⟩
    exact Nat.card_pos
  have hf : ∑ x, f x = H.index + Nat.card G := by
    unfold f
    rw [sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, smul_eq_mul, mul_one,
      Fintype.card_eq_nat_card]
  have hg : ∑ x, g x = Nat.card G + Nat.card K := by
    unfold g
    rw [sum_add_distrib, coset_burnside, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg (Nat.card G + ·) (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  have hle' := sum_le_sum hfg
  rw [hf, hg, add_comm H.index] at hle'
  have hcard := hle.antisymm (Nat.le_of_add_le_add_left hle')
  refine ⟨isComplement'_of_card_mul_and_disjoint (by rw [hcard, H.index_mul_card]) hd, ?_⟩
  intro x hx
  have heq := (sum_eq_sum_iff_of_le hfg).mp (by rw [hf, hg, hcard, add_comm]) x (mem_univ _)
  have hx' : 1 ≠ x := fun h ↦ hx (h ▸ K.one_mem)
  simpa only [f, g, ite_eq_right hx, ite_eq_right hx', zero_add, add_zero] using heq.symm

/-- **Ribes–Zalesskii, Theorem 4.6.1(c).** The kernel set of a
nontrivial proper subgroup is a subgroup exactly when the given
subgroup is a Frobenius complement. -/
theorem isIsolatedSubgroup_iff_kernelSet (hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    IsIsolatedSubgroup H ↔ ∃ K : Subgroup G, (K : Set G) = frobeniusKernelSet H := by
  refine ⟨fun h ↦ ⟨h.kernel, rfl⟩, ?_⟩
  rintro ⟨K, he⟩
  obtain ⟨hc, hn⟩ := kernelSet_coset_count he
  refine ⟨hb, ht, ?_⟩
  intro x g hx hx' hg
  have hn' : x ∉ K := fun hm ↦ hx' (disjoint_def.mp hc.disjoint hm hx)
  have hsub := (Nat.card_eq_one_iff_unique.mp (hn x hn')).1
  have hfix : (QuotientGroup.mk g⁻¹ : G ⧸ H) ∈ fixedBy (G ⧸ H) x :=
    fixed_coset_iff.mpr (by rwa [inv_inv])
  have hone : (QuotientGroup.mk 1 : G ⧸ H) ∈ fixedBy (G ⧸ H) x :=
    fixed_coset_iff.mpr (by rwa [inv_one, one_mul, mul_one])
  have hm := QuotientGroup.eq.mp (congrArg Subtype.val (hsub.elim ⟨_, hfix⟩ ⟨_, hone⟩))
  rwa [inv_inv, mul_one] at hm

end ProCGroups.FiniteGroups
