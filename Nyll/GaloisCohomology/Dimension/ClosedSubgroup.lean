/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimaryVanishing
public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroEquivalence
public import Nyll.GaloisCohomology.ClosedShapiro.CoinducedTorsion

/-!
# Cohomological dimension of a closed subgroup

Shapiro's lemma identifies classes on a closed subgroup with ambient
classes in coinduced coefficients. Coinduction preserves discrete
torsion over a compact group, without a bound on the exponent.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Primary vanishing transports along an additive equivalence. -/
theorem primaryComponent_eq_bot_of_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {p : ℕ} (e : M ≃+ N) (h : primaryComponent M p = ⊥) : primaryComponent N p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro x hx
  apply e.symm.injective
  rw [map_zero]
  exact primaryComponent_eq_bot_iff.mp h _ (by rw [← map_nsmul, hx, map_zero])

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable (H : Subgroup G) (hH : IsClosed (H : Set G))

include hH

/-- Ribes–Zalesskii, Theorem 7.3.1 (a), for ordinary p-dimension. -/
theorem pDimension_closedSubgroup_le (p : ℕ) : pDimension H p ≤ pDimension G p := by
  apply (pDimension_le_iff H p _).mpr
  intro i hi A _ _ ht
  have := subgroupCoinduced_discrete H A
  apply primaryComponent_eq_bot_of_equiv (closedShapiroEquiv H hH A i)
  exact (pDimension_le_iff G p _).mp le_rfl i hi _
    (subgroupCoinduced_action_continuous H A) (subgroupCoinduced_isAddTorsion H A ht)

/-- Ribes–Zalesskii, Theorem 7.3.1 (b), for strict p-dimension. -/
theorem strictPDimension_closedSubgroup_le (p : ℕ) :
    strictPDimension H p ≤ strictPDimension G p := by
  apply (strictPDimension_le_iff H p _).mpr
  intro i hi A _ _
  have := subgroupCoinduced_discrete H A
  apply primaryComponent_eq_bot_of_equiv (closedShapiroEquiv H hH A i)
  exact (strictPDimension_le_iff G p _).mp le_rfl i hi _
    (subgroupCoinduced_action_continuous H A)

/-- Cohomological dimension cannot increase on passage to a closed subgroup. -/
theorem dimension_closedSubgroup_le : dimension H ≤ dimension G :=
  iSup_mono fun p ↦ pDimension_closedSubgroup_le H hH p.val

/-- Strict cohomological dimension cannot increase on passage to a closed subgroup. -/
theorem strictDimension_closedSubgroup_le : strictDimension H ≤ strictDimension G :=
  iSup_mono fun p ↦ strictPDimension_closedSubgroup_le H hH p.val

end ContinuousCohomology
