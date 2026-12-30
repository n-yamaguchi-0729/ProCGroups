/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.ExponentVanishing

/-!
# The strict dimension bound

Multiplication by p and the resulting two short exact sequences give the
upper bound of Ribes–Zalesskii, Proposition 7.1.2.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) [LocallyCompactSpace G]

/-- Strict p-dimension exceeds ordinary p-dimension by at most one. -/
theorem strictPDimension_le_pDimension_add_one {p : ℕ} (hp : p.Prime) :
    strictPDimension G p ≤ pDimension G p + 1 := by
  apply (strictPDimension_le_iff G p _).mpr
  rintro (_ | i) hi A _ hA
  · rw [Nat.cast_zero] at hi
    exact (not_lt_of_ge zero_le hi).elim
  · have h := vanishesOnExponent_of_pDimension_lt hp
      (lt_of_le_of_lt (le_self_add : pDimension G p ≤ pDimension G p + 1) hi)
    rw [Nat.cast_succ] at hi
    have hi' := (ENat.add_lt_add_iff_right ENat.one_ne_top).mp hi
    exact primaryComponent_eq_bot_of_consecutive A hA
      (vanishesOnExponent_of_pDimension_lt hp hi') h

/-- Strict cohomological dimension exceeds ordinary dimension by at most one. -/
theorem strictDimension_le_dimension_add_one : strictDimension G ≤ dimension G + 1 := by
  refine iSup_le fun p ↦ (strictPDimension_le_pDimension_add_one G p.property).trans ?_
  exact add_le_add_left (le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) p) 1

end ContinuousCohomology
