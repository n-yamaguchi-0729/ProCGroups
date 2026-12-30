/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleQuotients

/-!
# Finite composition series with prescribed factors

The finite chain is written in ascending order, from the trivial subgroup
to the whole group. Normality is required only in the next subgroup.
This is the composition-series definition of Δ-groups in Ribes–Zalesskii,
§2.1.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

open Relation

universe u

variable (Δ : FiniteGroupClass.{u}) {G : Type u} [Group G]

/-- Adjacent terms of a composition series with factor in Δ. -/
def CompositionStep (K H : Subgroup G) : Prop :=
  K ≤ H ∧ ∃ _ : (K.subgroupOf H).Normal,
    IsSimpleGroup (H ⧸ K.subgroupOf H) ∧ Δ (H ⧸ K.subgroupOf H)

/-- Existence of a finite composition series with every factor in Δ. -/
def HasCompositionSeries (G : Type u) [Group G] : Prop :=
  ReflTransGen (CompositionStep Δ) (⊥ : Subgroup G) ⊤

variable {Δ}

/-- Successive terms are strictly increasing. -/
theorem CompositionStep.lt {K H : Subgroup G} (h : CompositionStep Δ K H) : K < H := by
  obtain ⟨hle, hn, hs, _⟩ := h
  apply lt_of_le_of_ne hle
  intro he
  have hne : K.subgroupOf H ≠ ⊤ := QuotientGroup.nontrivial_iff.mp hs.toNontrivial
  exact hne (he ▸ H.subgroupOf_self)

/-- An extension-closed class containing the trivial group and every
allowed simple factor contains the group at the end of the series. -/
theorem HasCompositionSeries.mem (h : HasCompositionSeries Δ G)
    {C : FiniteGroupClass.{u}} (h₁ : ContainsTrivialQuotients C) (hE : ExtensionClosed C)
    (hs : ∀ (S : Type u) [Group S] [IsSimpleGroup S], Δ S → C S) : C G := by
  suffices ha : ∀ H : Subgroup G, ReflTransGen (CompositionStep Δ) ⊥ H → C H from
    C.mem_of_mulEquiv Subgroup.topEquiv (ha ⊤ h)
  intro H hH
  induction hH with
  | refl => exact h₁.of_subsingleton inferInstance
  | @tail K H _ hstep ih =>
    obtain ⟨hle, hn, hsimple, hΔ⟩ := hstep
    exact hE (K.subgroupOf H) (C.mem_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle).symm ih)
      (hs _ hΔ)

/-- A series with factors in Δ forces every simple subnormal factor
to belong to Δ, independently of which series was used. -/
theorem HasCompositionSeries.mem_compositionClass (h : HasCompositionSeries Δ G) :
    compositionClass Δ G :=
  h.mem inferInstance (compositionClass_extensionClosed Δ)
    (fun S _ _ ↦ (compositionClass_simple_iff Δ S).mpr)

/-- Every group in a Δ-class has a composition series with factors in Δ.
Choose a maximal normal subgroup at each step and descend. -/
theorem hasCompositionSeries_of_mem (hG : compositionClass Δ G) :
    HasCompositionSeries Δ G := by
  have := hG.1
  have : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G ↦ (K : Set G))
    SetLike.coe_injective
  suffices ha : ∀ H : Subgroup G, compositionClass Δ H →
      ReflTransGen (CompositionStep Δ) ⊥ H from
    ha ⊤ ((compositionClass Δ).mem_of_mulEquiv Subgroup.topEquiv.symm hG)
  intro H
  induction H using WellFounded.induction (wellFounded_lt (α := Subgroup G)) with
  | h H ih =>
    intro hH
    by_cases he : H = ⊥
    · exact he.symm ▸ ReflTransGen.refl
    have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr he
    obtain ⟨K, hn, ht, hs⟩ := exists_simple_quotient H
    let L := K.map H.subtype
    have hLK : L.subgroupOf H = K :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective K
    have hlt : L < H := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le K) ?_
      intro heq
      rw [heq, Subgroup.subgroupOf_self] at hLK
      exact ht hLK.symm
    have hL : compositionClass Δ L :=
      (compositionClass Δ).mem_of_mulEquiv (K.equivMapOfInjective H.subtype H.subtype_injective)
        (compositionClass_normalSubgroupClosed Δ K hH)
    refine (ih L hlt hL).tail ⟨hlt.le, ?_⟩
    rw [hLK]
    exact ⟨hn, hs, hH.2 _ (HasSubnormalFactor.of_surjective (QuotientGroup.mk'_surjective K))⟩

/-- The description by subnormal factors agrees with the definition by
a composition series. -/
theorem compositionClass_iff_hasCompositionSeries :
    compositionClass Δ G ↔ HasCompositionSeries Δ G :=
  ⟨hasCompositionSeries_of_mem, HasCompositionSeries.mem_compositionClass⟩

end ProCGroups.FiniteGroupClass
