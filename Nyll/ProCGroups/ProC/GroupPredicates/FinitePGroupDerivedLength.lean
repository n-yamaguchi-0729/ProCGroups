/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.WreathDerivedLength
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.FiniteGroups.ExactSequenceClosure
public import Mathlib.Data.ZMod.Basic

/-!
# Unbounded derived length among finite p-groups

Repeated regular wreath products give examples of arbitrary derived
length with every term a finite p-group.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass WreathProducts SemidirectProduct

variable (p : ℕ) [Fact p.Prime]

/-- For each n there is a finite p-group of derived length exactly n + 1. -/
theorem exists_pGroup_derived_length (n : ℕ) :
    ∃ (G : Type) (_ : Group G), pGroup p G ∧
      Subgroup.derivedSeries G n ≠ ⊥ ∧ Subgroup.derivedSeries G (n + 1) = ⊥ := by
  let B := Multiplicative (ZMod p)
  have hB : pGroup p B := by
    refine ⟨inferInstance, IsPGroup.of_card (n := 1) ?_⟩
    rw [Nat.card_congr (Multiplicative.toAdd : B ≃ ZMod p), Nat.card_eq_fintype_card,
      ZMod.card, pow_one]
  induction n with
  | zero =>
    refine ⟨B, inferInstance, hB, top_ne_bot, ?_⟩
    exact le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id B))
  | succ n ih =>
    obtain ⟨A, ga, hA, ha, ha'⟩ := ih
    let W := PermutationalWreathProduct A B B
    have hC := pGroup_fullFormation p
    have hW : pGroup p W := extensionClosed_iff_shortExact.mp
      hC.melnikovFormation.extensionClosed inl rightHom inl_injective
      (MonoidHom.mulExact_iff.mpr range_inl_eq_ker_rightHom.symm) rightHom_surjective
      (hC.melnikovFormation.formation.finiteProductClosed fun _ ↦ hA) hB
    exact ⟨W, inferInstance, hW, mt (derivedSeries_wreath_eq_bot_iff A B n).mp ha,
      (derivedSeries_wreath_eq_bot_iff A B (n + 1)).mpr ha'⟩

end ProCGroups
