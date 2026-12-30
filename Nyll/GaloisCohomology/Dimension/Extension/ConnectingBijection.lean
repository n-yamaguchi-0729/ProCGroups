/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.FixedLifting

/-!
# Dimension shifting on continuous classes

Surjectivity and injectivity of the connecting map are proved separately.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [LocallyCompactSpace G] (S : ShortComplex (TopRep.{u} ℤ G))
  (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact)

/-- Vanishing of the preceding middle group yields injectivity. -/
theorem injective_connecting_of_vanishing (i : ℕ)
    (h : ∀ y : continuousCohomology i S.X₂, y = 0) :
    Function.Injective (discreteCoefficientConnecting S hS i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := exists_continuousCohomology_preimage_of_connecting_eq_zero S hS i x hx
  rw [h y, map_zero]

/-- Vanishing of the following middle group yields surjectivity. -/
theorem surjective_connecting_of_vanishing (i : ℕ)
    (h : ∀ y : continuousCohomology (i + 1) S.X₂, y = 0) :
    Function.Surjective (discreteCoefficientConnecting S hS i) :=
  fun x ↦ exists_discreteCoefficientConnecting_preimage_of_map_eq_zero S hS i x (h _)

end ContinuousCohomology
