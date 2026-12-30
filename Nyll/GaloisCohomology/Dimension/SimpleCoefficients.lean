/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Order.Atoms
public import Mathlib.LinearAlgebra.Quotient.Card
public import Nyll.GaloisCohomology.Dimension.PrimaryCriterion

/-!
# Simple discrete coefficients

Use simplicity of the lattice of invariant submodules of the underlying
integral representation. The coefficient topology is discrete, so there
is no additional closedness condition on these submodules.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Simplicity of an integral representation as a G-module. -/
abbrev IsSimpleCoefficient (A : TopRep.{u} ℤ G) : Prop :=
  let _ : Module ℤ A := A.hV2
  IsSimpleOrder (Subrepresentation A.ρ.toRepresentation)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A nonsimple, nonzero coefficient module has a proper nonzero invariant submodule. -/
theorem exists_proper_invariant_submodule (A : TopRep.{u} ℤ G) [Nontrivial A]
    (hA : ¬ IsSimpleCoefficient A) :
    let _ : Module ℤ A := A.hV2
    ∃ W : Submodule ℤ A, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g : G, W ≤ W.comap (A.ρ g).toLinearMap := by
  let : Module ℤ A := A.hV2
  let L := Subrepresentation A.ρ.toRepresentation
  have : Nontrivial L :=
    ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Submodule ℤ A) (congrArg Subrepresentation.toSubmodule h)⟩⟩
  by_contra h
  apply hA
  refine IsSimpleOrder.mk fun V ↦ ?_
  by_cases hv : V.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hv)
  right
  by_contra ht
  have ht' : V.toSubmodule ≠ ⊤ := fun he ↦ ht (Subrepresentation.toSubmodule_injective he)
  exact h ⟨V.toSubmodule, hv, ht', fun g _ hx ↦ V.apply_mem_toSubmodule g hx⟩

/-- The two factors of a proper nonzero submodule of a finite module are smaller. -/
theorem card_submodule_and_quotient_lt {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (W : Submodule ℤ M) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    Nat.card W < Nat.card M ∧ Nat.card (M ⧸ W) < Nat.card M := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hb
  have : Nontrivial (M ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr ht
  have : Finite (M ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  let : Fintype W := Fintype.ofFinite W
  let : Fintype (M ⧸ W) := Fintype.ofFinite (M ⧸ W)
  have hW : 1 < Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hQ : 1 < Nat.card (M ⧸ W) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [W.card_eq_card_quotient_mul_card]
  constructor
  · simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hQ (Nat.card_pos : 0 < Nat.card W)
  · simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hW
      (Nat.card_pos : 0 < Nat.card (M ⧸ W))

end ContinuousCohomology
