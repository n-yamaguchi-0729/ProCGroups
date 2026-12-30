/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimaryVanishing
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

/-!
# Invariance of cohomological dimension under topological group isomorphisms

Restriction along an equivalence is injective for every discrete coefficient
module. The restricted action remains jointly continuous.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (e : H ≃ₜ* G) (p : ℕ)

private theorem primary_vanishing_of_equiv (i : ℕ) (A : TopRep.{u} ℤ G)
    (h : primaryComponent (continuousCohomology i (res e.toMonoidHom A)) p = ⊥) :
    primaryComponent (continuousCohomology i A) p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro x hx
  apply restriction_equiv_injective e A i
  rw [map_zero]
  exact primaryComponent_eq_bot_iff.mp h _ (by rw [← map_nsmul, hx, map_zero])

include e

private theorem pDimension_le_of_equiv : pDimension G p ≤ pDimension H p := by
  apply (pDimension_le_iff G p _).mpr
  intro i hi A _ hA ht
  have : DiscreteTopology (res e.toMonoidHom A) := inferInstanceAs (DiscreteTopology A)
  apply primary_vanishing_of_equiv e
  exact (pDimension_le_iff H p _).mp le_rfl i hi (res e.toMonoidHom A)
    (hA.comp (e.continuous.prodMap continuous_id)) ht

/-- Ordinary p-dimension is invariant under continuous group equivalences. -/
theorem pDimension_congr : pDimension H p = pDimension G p :=
  le_antisymm (pDimension_le_of_equiv e.symm p) (pDimension_le_of_equiv e p)

private theorem strictPDimension_le_of_equiv : strictPDimension G p ≤ strictPDimension H p := by
  apply (strictPDimension_le_iff G p _).mpr
  intro i hi A _ hA
  have : DiscreteTopology (res e.toMonoidHom A) := inferInstanceAs (DiscreteTopology A)
  apply primary_vanishing_of_equiv e
  exact (strictPDimension_le_iff H p _).mp le_rfl i hi (res e.toMonoidHom A)
    (hA.comp (e.continuous.prodMap continuous_id))

/-- Strict p-dimension is invariant under continuous group equivalences. -/
theorem strictPDimension_congr : strictPDimension H p = strictPDimension G p :=
  le_antisymm (strictPDimension_le_of_equiv e.symm p) (strictPDimension_le_of_equiv e p)

end ContinuousCohomology
