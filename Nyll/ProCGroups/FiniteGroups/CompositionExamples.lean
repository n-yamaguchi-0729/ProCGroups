/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.MelnikovClassification
public import Nyll.ProCGroups.FiniteGroups.SimpleFactors
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.FiniteGroups.Solvable

/-!
# Composition factors of solvable groups and p-groups

Ribes–Zalesskii, §2.1. For a single allowed simple group S, the Δ-class
is subgroup closed exactly when S is abelian. Thus a nonabelian simple
group gives a Melnikov formation which is not a variety.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- Two Melnikov formations coincide if they have the same simple members. -/
theorem MelnikovFormation.eq_of_simple_iff {C D : FiniteGroupClass.{u}}
    (hC : MelnikovFormation C) (hD : MelnikovFormation D)
    (h : ∀ (S : Type u) [Group S] [IsSimpleGroup S], C S ↔ D S) : C = D := by
  have hs : simpleMembers C = simpleMembers D := by
    apply eq_of_mem_iff
    intro S _
    constructor
    · rintro ⟨hc, hi⟩
      exact ⟨(h S).mp hc, hi⟩
    · rintro ⟨hd, hi⟩
      exact ⟨(h S).mpr hd, hi⟩
  exact hC.compositionClass_simpleMembers.symm.trans
    ((congrArg compositionClass hs).trans hD.compositionClass_simpleMembers)

/-- Finite solvable groups are exactly the finite groups with abelian
composition factors. -/
theorem solvable_eq_compositionClass_abelian :
    solvable.{u} = compositionClass abelian := by
  apply solvable_melnikovFormation.eq_of_simple_iff (compositionClass_melnikovFormation _)
  intro S _ _
  rw [compositionClass_simple_iff]
  exact and_congr_right fun _ ↦ IsSimpleGroup.comm_iff_isSolvable.symm

variable (S : Type u) [Group S] [Finite S]

/-- The Δ-class with the cyclic group of prime order p as its single
allowed factor is exactly the class of finite p-groups. -/
theorem simpleFactors_eq_pGroup {p : ℕ} [Fact p.Prime] (hc : Nat.card S = p) :
    simpleFactors S = pGroup p := by
  apply (simpleFactors_melnikovFormation S).eq_of_simple_iff
    (pGroup_fullFormation p).melnikovFormation
  intro T _ ht
  rw [simpleFactors_simple_iff]
  constructor
  · rintro ⟨e⟩
    have hc' := (Nat.card_congr e.toEquiv).trans hc
    exact ⟨Finite.of_equiv S e.symm.toEquiv, IsPGroup.of_card (n := 1) (hc'.trans (pow_one p).symm)⟩
  · rintro ⟨hf, hp⟩
    have hc' := hp.isSimpleGroup_iff_card_eq.mp ht
    have := isCyclic_of_prime_card hc
    have := isCyclic_of_prime_card hc'
    exact ⟨mulEquivOfCyclicCardEq (hc'.trans hc.symm)⟩

/-- For nonabelian simple S the failure of subgroup closure can
already be witnessed inside S itself. -/
theorem simpleFactors_subgroupClosed_iff [IsSimpleGroup S] :
    SubgroupClosed (simpleFactors S) ↔ IsMulCommutative S := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (1 : S)
    let H := Subgroup.zpowers x
    have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr hx)
    obtain ⟨N, hn, hs, hQ⟩ := exists_simple_quotient_mem (h H (self_mem_simpleFactors S))
    obtain ⟨e⟩ : Nonempty ((H ⧸ N) ≃* S) := hQ
    have : IsCyclic (H ⧸ N) :=
      isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    exact e.isMulCommutative.mp IsCyclic.isMulCommutative
  · intro h
    let : CommGroup S := { mul_comm := fun _ _ ↦ mul_comm' _ _ }
    have : Fact (Nat.card S).Prime := ⟨IsSimpleGroup.prime_card⟩
    rw [simpleFactors_eq_pGroup S (p := Nat.card S) rfl]
    intro G _ H hG
    exact pGroup_subgroupClosed (Nat.card S) H hG

/-- In particular the singleton class of factors yields a variety exactly
for abelian simple S. -/
theorem simpleFactors_variety_iff [IsSimpleGroup S] :
    Variety (simpleFactors S) ↔ IsMulCommutative S := by
  rw [← simpleFactors_subgroupClosed_iff]
  have h := (simpleFactors_melnikovFormation S).formation
  exact ⟨fun hv ↦ hv.subgroupClosed, fun hs ↦
    ⟨hs, h.quotientClosed, h.finiteProductClosed⟩⟩

end ProCGroups.FiniteGroupClass
