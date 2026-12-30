/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.DiscreteQuotient
public import Nyll.ProCGroups.LocalWeight.CardinalInvariantsAndLocalWeight

/-!
# Clopen sets and discrete quotients
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open TopologicalSpace
open scoped Cardinal

universe u

variable (X : Type u) [TopologicalSpace X]

/-- The bundled clopens also count the clopen cardinal. -/
theorem mk_clopens : #(Clopens X) = rho X :=
  Cardinal.mk_congr
    (show Clopens X ≃ {U : Set X // IsClopen U} from
      ⟨fun U ↦ ⟨U, U.isClopen⟩, fun U ↦ ⟨U.val, U.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Clopen sets form an infinite family on an infinite Stone space. -/
theorem aleph0_le_rho [T1Space X] [ZeroDimensionalSpace X] [Infinite X] :
    ℵ₀ ≤ rho X := by
  have hi := infinite_familySubtype_of_basis X isTopologicalBasis_isClopen
  exact Cardinal.aleph0_le_mk {U : Set X // IsClopen U}

/-- The partition into a clopen set and its complement determines the
set up to a bit, which records whether it contains a fixed point. -/
theorem exists_embedding_clopens_discreteQuotient [Nonempty X] :
    Nonempty (Clopens X ↪ DiscreteQuotient X × Bool) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let c : Clopens X → DiscreteQuotient X × Bool :=
    fun U ↦ (DiscreteQuotient.ofIsClopen U.isClopen, decide (x₀ ∈ U))
  refine ⟨⟨c, ?_⟩⟩
  intro U V h
  have hd : decide (x₀ ∈ U) = decide (x₀ ∈ V) := congrArg Prod.snd h
  have hb : x₀ ∈ U ↔ x₀ ∈ V := by
    exact decide_eq_true_iff.symm.trans ((iff_of_eq (congrArg (· = true) hd)).trans
      decide_eq_true_iff)
  apply Clopens.ext
  ext x
  have he : (x₀ ∈ U ↔ x ∈ U) = (x₀ ∈ V ↔ x ∈ V) :=
    congrArg (fun d : DiscreteQuotient X ↦ d.toSetoid x₀ x) (congrArg Prod.fst h)
  by_cases h₀ : x₀ ∈ U
  · rw [iff_true_intro h₀, iff_true_intro (hb.mp h₀), true_iff, true_iff] at he
    exact Iff.of_eq he
  · rw [iff_false_intro h₀, iff_false_intro (mt hb.mpr h₀), false_iff, false_iff] at he
    exact not_iff_not.mp (Iff.of_eq he)

end ProCGroups.LocalWeight
