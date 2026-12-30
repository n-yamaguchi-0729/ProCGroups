/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FactorsOfExtensions
public import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Classes of finite groups defined by simple factors

Ribes–Zalesskii, §2.1. We specify a Δ-class by its simple subnormal
factors. Normal subgroups, quotients and extensions preserve the condition,
giving a Melnikov formation (an NE-formation in the book).
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- Classes of finite groups agree if they have the same members. -/
theorem eq_of_mem_iff {C D : FiniteGroupClass.{u}}
    (h : ∀ (G : Type u) [Group G], C G ↔ D G) : C = D := by
  have hp : C.pred = D.pred := funext fun G ↦ funext fun _ ↦ propext (h G)
  cases C
  cases D
  cases hp
  rfl

/-- The Δ-class: finite groups all of whose simple subnormal factors
belong to Δ. Only the simple members of Δ affect this definition. -/
def compositionClass (Δ : FiniteGroupClass.{u}) : FiniteGroupClass.{u} where
  pred G _ := Finite G ∧ ∀ (S : Type u) [Group S] [IsSimpleGroup S],
    HasSubnormalFactor G S → Δ S
  finite_of_mem h := h.1
  mem_of_mulEquiv e h := by
    have := h.1
    refine ⟨Finite.of_equiv _ e.toEquiv, fun S _ _ hS ↦ h.2 S ?_⟩
    exact hS.lift (q := e.toMonoidHom) e.surjective

variable (Δ : FiniteGroupClass.{u})

/-- Within the simple groups the specified class is recovered. -/
theorem compositionClass_simple_iff (S : Type u) [Group S] [IsSimpleGroup S] :
    compositionClass Δ S ↔ Δ S := by
  constructor
  · exact fun h ↦ h.2 S (HasSubnormalFactor.self S)
  · intro h
    refine ⟨finite h, fun T _ _ hT ↦ ?_⟩
    obtain ⟨e⟩ := hT.equiv_of_simple
    exact Δ.mem_of_mulEquiv e.symm h

instance compositionClass_containsTrivialQuotients :
    ContainsTrivialQuotients (compositionClass Δ) where
  of_subsingleton h := by
    refine ⟨inferInstance, fun _ _ _ hs ↦ ?_⟩
    exact (not_nontrivial_iff_subsingleton.mpr h hs.nontrivial).elim

/-- Normal subgroups preserve the condition on simple factors. -/
theorem compositionClass_normalSubgroupClosed : NormalSubgroupClosed (compositionClass Δ) := by
  intro G _ N hn hG
  have := hG.1
  exact ⟨inferInstance, fun S _ _ hs ↦ hG.2 S (hs.of_subnormal hn.isSubnormal)⟩

/-- Taking a quotient cannot introduce new simple factors. -/
theorem compositionClass_quotientClosed : QuotientClosed (compositionClass Δ) := by
  intro G _ N _ hG
  have := hG.1
  exact ⟨Finite.of_surjective _ (QuotientGroup.mk'_surjective N),
    fun S _ _ hs ↦ hG.2 S (hs.lift (QuotientGroup.mk'_surjective N))⟩

/-- A simple factor in an extension occurs in its kernel or quotient. -/
theorem compositionClass_extensionClosed : ExtensionClosed (compositionClass Δ) := by
  intro G _ N _ hN hQ
  have := hN.1
  have := hQ.1
  refine ⟨Finite.of_subgroup_quotient N, fun S _ _ hs ↦ ?_⟩
  exact ((HasSubnormalFactor.iff_normal_or_quotient N).mp hs).elim (hN.2 S) (hQ.2 S)

/-- **Ribes–Zalesskii, §2.1.** Every Δ-class is a Melnikov formation. -/
theorem compositionClass_melnikovFormation : MelnikovFormation (compositionClass Δ) :=
  melnikovFormation_of_closure inferInstance (compositionClass_normalSubgroupClosed Δ)
    (compositionClass_quotientClosed Δ) (compositionClass_extensionClosed Δ)

end ProCGroups.FiniteGroupClass
