/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CompositionClasses

/-!
# Groups with one allowed isomorphism type of simple factor

Ribes–Zalesskii, §2.1. The class of S-groups is the Δ-class attached to
the single isomorphism type of the finite simple group S.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable (S : Type u) [Group S] [Finite S]

/-- The finite-group class consisting of copies of a fixed finite group. -/
def isomorphismClass : FiniteGroupClass.{u} where
  pred G _ := Nonempty (G ≃* S)
  finite_of_mem := by
    rintro G _ ⟨e⟩
    exact Finite.of_equiv S e.symm.toEquiv
  mem_of_mulEquiv := by
    rintro G H _ _ e ⟨d⟩
    exact ⟨e.symm.trans d⟩

/-- The class of groups all of whose composition factors are copies of S. -/
def simpleFactors : FiniteGroupClass.{u} := compositionClass (isomorphismClass S)

/-- The class of S-groups is closed under quotients, finite subdirect
products, normal subgroups and extensions. -/
theorem simpleFactors_melnikovFormation : MelnikovFormation (simpleFactors S) :=
  compositionClass_melnikovFormation _

/-- Among simple groups the class selects just the given isomorphism type. -/
theorem simpleFactors_simple_iff (T : Type u) [Group T] [IsSimpleGroup T] :
    simpleFactors S T ↔ Nonempty (T ≃* S) :=
  compositionClass_simple_iff _ _

/-- S itself belongs to the class of S-groups. -/
theorem self_mem_simpleFactors [IsSimpleGroup S] : simpleFactors S S :=
  (simpleFactors_simple_iff S S).mpr ⟨MulEquiv.refl S⟩

/-- Distinct isomorphism types of finite simple groups specify distinct
classes of S-groups. -/
theorem simpleFactors_eq_iff [IsSimpleGroup S] (T : Type u) [Group T] [Finite T] :
    simpleFactors S = simpleFactors T ↔ Nonempty (S ≃* T) := by
  constructor
  · intro h
    exact (simpleFactors_simple_iff T S).mp (h ▸ self_mem_simpleFactors S)
  · rintro ⟨e⟩
    have he : isomorphismClass S = isomorphismClass T := by
      apply eq_of_mem_iff
      intro G _
      exact ⟨fun ⟨d⟩ ↦ ⟨d.trans e⟩, fun ⟨d⟩ ↦ ⟨d.trans e.symm⟩⟩
    exact congrArg compositionClass he

end ProCGroups.FiniteGroupClass
