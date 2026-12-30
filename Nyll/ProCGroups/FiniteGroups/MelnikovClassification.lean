/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CompositionSeries

/-!
# Melnikov formations and their simple members

Ribes–Zalesskii, §2.1. The correspondence sends a Melnikov formation to
its class of simple members and a class of finite simple groups to the
groups having a composition series with factors in that class. Allowing
the empty class of simple groups accounts for the formation consisting
only of trivial groups.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- Keep exactly the simple members of a finite-group class. -/
def simpleMembers (C : FiniteGroupClass.{u}) : FiniteGroupClass.{u} where
  pred G _ := C G ∧ IsSimpleGroup G
  finite_of_mem h := finite h.1
  mem_of_mulEquiv e h := by
    have := h.2
    exact ⟨C.mem_of_mulEquiv e h.1, e.symm.isSimpleGroup⟩

variable {C Δ : FiniteGroupClass.{u}}

/-- The simple members of a Δ-class are exactly the allowed simple
isomorphism types. -/
theorem simpleMembers_compositionClass :
    simpleMembers (compositionClass Δ) = simpleMembers Δ := by
  apply eq_of_mem_iff
  intro S _
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨(compositionClass_simple_iff Δ S).mp h, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨(compositionClass_simple_iff Δ S).mpr h, hs⟩

/-- **Ribes–Zalesskii, §2.1, converse.** A Melnikov formation consists
precisely of the groups whose composition factors are its simple members. -/
theorem MelnikovFormation.compositionClass_simpleMembers (hC : MelnikovFormation C) :
    compositionClass (simpleMembers C) = C := by
  apply eq_of_mem_iff
  intro G _
  constructor
  · intro hG
    exact (hasCompositionSeries_of_mem hG).mem hC.containsTrivialQuotients
      hC.extensionClosed fun _ _ _ h ↦ h.1
  · intro hG
    exact ⟨finite hG, fun _ _ hs h ↦ ⟨hC.of_subnormalFactor hG h, hs⟩⟩

/-- Membership in a Melnikov formation is detected by a composition
series with all simple factors in the formation. -/
theorem MelnikovFormation.mem_iff_hasCompositionSeries (hC : MelnikovFormation C)
    (G : Type u) [Group G] : C G ↔ HasCompositionSeries C G := by
  constructor
  · exact fun h ↦ hasCompositionSeries_of_mem
      ⟨finite h, fun _ _ _ hs ↦ hC.of_subnormalFactor h hs⟩
  · exact fun h ↦ h.mem hC.containsTrivialQuotients hC.extensionClosed fun _ _ _ hs ↦ hs

/-- A nontrivial group in a Melnikov formation yields a simple member
by passage to a quotient. -/
theorem MelnikovFormation.exists_simple_member (hC : MelnikovFormation C)
    {G : Type u} [Group G] [Nontrivial G] (hG : C G) :
    ∃ (N : Subgroup G) (_ : N.Normal), simpleMembers C (G ⧸ N) := by
  have := finite hG
  obtain ⟨N, hn, _, hs⟩ := exists_simple_quotient G
  exact ⟨N, hn, hC.quotientClosed N hG, hs⟩

/-- The correspondence between Melnikov formations and classes of finite
simple groups is bijective. -/
def melnikovEquivSimpleClasses :
    {C : FiniteGroupClass.{u} // MelnikovFormation C} ≃
      {Δ : FiniteGroupClass.{u} // ∀ G [Group G], Δ G → IsSimpleGroup G} where
  toFun C := ⟨simpleMembers C.val, fun _ _ h ↦ h.2⟩
  invFun Δ := ⟨compositionClass Δ.val, compositionClass_melnikovFormation _⟩
  left_inv C := Subtype.ext C.property.compositionClass_simpleMembers
  right_inv Δ := by
    apply Subtype.ext
    change simpleMembers (compositionClass Δ.val) = Δ.val
    rw [simpleMembers_compositionClass]
    exact eq_of_mem_iff fun G _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Δ.property G h⟩⟩

end ProCGroups.FiniteGroupClass
