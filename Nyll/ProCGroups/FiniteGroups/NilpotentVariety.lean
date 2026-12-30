/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CompositionExamples

/-!
# The variety of finite nilpotent groups

Ribes–Zalesskii, §2.1. Finite nilpotent groups form a variety. Their
simple members are exactly the simple solvable groups, so the associated
Δ-class consists of all finite solvable groups.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- Subgroups of finite nilpotent groups belong to the class. -/
theorem nilpotent_subgroupClosed : SubgroupClosed nilpotent.{u} := by
  rintro G _ H ⟨hfin, hn⟩
  exact ⟨inferInstance, inferInstance⟩

/-- A finite direct product of finite nilpotent groups is nilpotent. -/
theorem nilpotent_finiteProductClosed : FiniteProductClosed nilpotent.{u} := by
  intro ι _ G _ hG
  have hf (i) := finite (hG i)
  have hn (i) : Group.IsNilpotent (G i) := (hG i).2
  exact ⟨inferInstance, inferInstance⟩

/-- The class of finite nilpotent groups is a variety. -/
theorem nilpotent_variety : Variety nilpotent.{u} :=
  ⟨nilpotent_subgroupClosed, nilpotent_quotientClosed, nilpotent_finiteProductClosed⟩

/-- In particular nilpotence is preserved by finite subdirect products. -/
theorem nilpotent_formation : Formation nilpotent.{u} :=
  variety_formation nilpotent_variety nilpotent_isomClosed

/-- Finite cyclic groups are abelian. -/
theorem cyclic_to_abelian {G : Type u} [Group G] (h : cyclic G) : abelian G := by
  have := h.2
  have : IsMulCommutative G := IsCyclic.isMulCommutative
  exact ⟨h.1, fun x y ↦ mul_comm' x y⟩

/-- Finite abelian groups are nilpotent. -/
theorem abelian_to_nilpotent {G : Type u} [Group G] (h : abelian G) : nilpotent G := by
  let : CommGroup G := { mul_comm := h.2 }
  exact ⟨h.1, inferInstance⟩

/-- Finite solvable groups are precisely the groups all of whose simple
composition factors are nilpotent. -/
theorem solvable_eq_compositionClass_nilpotent :
    solvable.{u} = compositionClass nilpotent := by
  apply solvable_melnikovFormation.eq_of_simple_iff (compositionClass_melnikovFormation _)
  intro S _ _
  rw [compositionClass_simple_iff]
  constructor
  · exact fun h ↦ abelian_to_nilpotent ⟨h.1, IsSimpleGroup.comm_iff_isSolvable.mpr h.2⟩
  · rintro ⟨hf, hn⟩
    exact ⟨hf, inferInstance⟩

end ProCGroups.FiniteGroupClass
