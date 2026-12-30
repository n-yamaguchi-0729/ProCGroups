/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleWreathSeparation
public import Nyll.ProCGroups.FiniteGroups.SimpleProductDecomposition
public import Nyll.ProCGroups.FiniteGroups.ExactSequenceClosure
public import Nyll.ProCGroups.FiniteGroups.CompositionClasses
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Formations of simple products outside extension and subgroup closure

Ribes–Zalesskii, §2.1. For a nonempty collection of nonabelian simple groups
the simple product formation is neither a variety nor a Δ-class. The failure
of extension closure also holds when abelian simple groups are allowed.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

open WreathProducts SemidirectProduct

universe u

variable {Δ : FiniteGroupClass.{u}} {S : Type u} [Group S] [IsSimpleGroup S]

/-- If all allowed simple groups are nonabelian and one such group exists,
the simple product formation fails to be closed under subgroups. -/
theorem simpleProducts_not_subgroupClosed (hS : Δ S)
    (hna : ∀ (T : Type u) [Group T] [IsSimpleGroup T], Δ T → ¬IsMulCommutative T) :
    ¬SubgroupClosed (simpleProducts Δ) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : S)
  let H := Subgroup.zpowers x
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr hx)
  obtain ⟨y, hy⟩ := exists_ne (1 : H)
  obtain ⟨T, g, hs, hT, f, hf, _⟩ := (h H ((simpleProducts_simple_iff Δ S).mpr hS)).2 _ hy
  have := isCyclic_of_surjective f hf
  exact hna T hT IsCyclic.isMulCommutative

/-- The formation of finite products of groups in a nonempty family of
nonabelian simple groups is not a variety. -/
theorem simpleProducts_not_variety (hS : Δ S)
    (hna : ∀ (T : Type u) [Group T] [IsSimpleGroup T], Δ T → ¬IsMulCommutative T) :
    ¬Variety (simpleProducts Δ) :=
  fun h ↦ simpleProducts_not_subgroupClosed hS hna h.subgroupClosed

/-- The regular wreath product of S by S witnesses failure of extension closure. -/
theorem simpleProducts_not_extensionClosed (hS : Δ S) :
    ¬ExtensionClosed (simpleProducts Δ) := by
  intro h
  have := finite hS
  let := Fintype.ofFinite S
  have hmem := (simpleProducts_simple_iff Δ S).mpr hS
  obtain ⟨b, hb⟩ := exists_ne (1 : S)
  have hmove : b • (1 : S) ≠ 1 := by rw [smul_eq_mul, mul_one]; exact hb
  apply not_simpleProducts_of_moved S Δ hmove
  exact extensionClosed_iff_shortExact.mp h inl rightHom inl_injective
    (MonoidHom.mulExact_iff.mpr range_inl_eq_ker_rightHom.symm) rightHom_surjective
    ((simpleProducts_formation Δ).finiteProductClosed fun _ ↦ hmem) hmem

/-- Once a simple group is allowed, no choice of allowed composition
factors gives the class of simple products. -/
theorem simpleProducts_ne_compositionClass (hS : Δ S) (Λ : FiniteGroupClass.{u}) :
    simpleProducts Δ ≠ compositionClass Λ :=
  fun h ↦ simpleProducts_not_extensionClosed hS (h.symm ▸ compositionClass_extensionClosed Λ)

end ProCGroups.FiniteGroupClass
