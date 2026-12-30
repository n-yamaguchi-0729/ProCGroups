/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.FiniteCriterion
public import Nyll.GaloisCohomology.Topology.ContinuousShapiro

/-!
# Dimension bounds on open subgroups

For the downward inequality only surjectivity in Shapiro's lemma is
needed. An exponent for the coefficient module is preserved by coinduction.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {p i : ℕ} (U : OpenSubgroup G)

/-- Open coinduction preserves the exponent of a module. -/
theorem nsmul_openCoinduced_eq_zero (A : TopRep.{u} ℤ U.toSubgroup)
    (he : ∀ a : A, p • a = 0) (x : openCoinduced U A) : p • x = 0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  exact he (x.val g)

variable [CompactSpace G]

/-- A fixed degree of vanishing for p-killed coefficients descends to open subgroups. -/
theorem VanishesOnExponent.openSubgroup (h : VanishesOnExponent G p i) :
    VanishesOnExponent U.toSubgroup p i := by
  intro A _ hA he x
  have := openCoinduced_discrete U A hA
  obtain ⟨y, rfl⟩ := openShapiroRestriction_surjective U A i x
  have hy := h _ (openCoinduced_action_continuous U A hA) (nsmul_openCoinduced_eq_zero U A he) y
  rw [hy, map_zero]

/-- Passing to an open subgroup cannot increase cohomological p-dimension. -/
theorem pDimension_openSubgroup_le (hp : p.Prime) :
    pDimension U.toSubgroup p ≤ pDimension G p := by
  apply (pDimension_le_iff_vanishesOnExponent hp _).mpr
  exact fun _ hi ↦ (vanishesOnExponent_of_pDimension_lt hp hi).openSubgroup U

end ContinuousCohomology
