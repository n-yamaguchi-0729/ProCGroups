/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoinductionTrace

/-!
# Surjectivity of the open subgroup trace

Extending the orbit map on the subgroup by zero gives an explicit lift
of every coefficient vector, including when p divides the index.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (H : Subgroup G) (hH : IsOpen (H : Set G)) (A : TopRep.{u} ℤ G)
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

/-- The orbit map on the subgroup, extended by zero to the ambient group. -/
def coinducedSingle (a : A) : coinducedRestriction H A := by
  classical
  let f (g : G) := if g ∈ H then A.ρ g a else 0
  have hc : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen hH, hH⟩
  have hf : Continuous f := by
    apply Continuous.if _ (hA.comp (continuous_id.prodMk continuous_const)) continuous_const
    intro g hg
    exact (show g ∈ (∅ : Set G) from hc.frontier_eq ▸ hg).elim
  refine ⟨⟨f, hf⟩, ?_⟩
  intro h g
  change f ((h : G) * g) = A.ρ (h : G) (f g)
  by_cases hg : g ∈ H
  · simp only [f, ite_eq_left (H.mul_mem h.property hg), ite_eq_left hg]
    exact congrArg (fun t : A →L[ℤ] A ↦ t a) (map_mul A.ρ (h : G) g)
  · have h' := mt (H.mul_mem_cancel_left h.property).mp hg
    simp only [f, ite_eq_right h', ite_eq_right hg, map_zero]

/-- The trace has a single nonzero contribution on the chosen lift. -/
theorem coinductionCoordinate_single [DecidableEq (G ⧸ H)] (a : A) (q : G ⧸ H) :
    coinductionCoordinate H A q (coinducedSingle H hH A hA a) =
      if q = ((1 : G) : G ⧸ H) then a else 0 := by
  classical
  induction q using Quotient.inductionOn with
  | h g =>
    change A.ρ g (if g⁻¹ ∈ H then A.ρ g⁻¹ a else 0) =
      if (g : G ⧸ H) = ((1 : G) : G ⧸ H) then a else 0
    by_cases hg : g⁻¹ ∈ H
    · rw [ite_eq_left hg, ite_eq_left (QuotientGroup.eq.mpr (by rwa [mul_one]))]
      have hm := congrArg (fun t : A →L[ℤ] A ↦ t a) (map_mul A.ρ g g⁻¹)
      rw [mul_inv_cancel, map_one] at hm
      exact hm.symm
    · have hg' : (g : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
        rw [Ne, QuotientGroup.eq, mul_one]
        exact hg
      rw [ite_eq_right hg, map_zero, ite_eq_right hg']

include hH hA in
/-- The coefficient trace at an open finite-index subgroup is surjective. -/
theorem coinductionTrace_surjective [H.FiniteIndex] :
    Function.Surjective (coinductionTrace H A) := by
  classical
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  intro a
  refine ⟨coinducedSingle H hH A hA a, ?_⟩
  rw [coinductionTrace_apply]
  simp only [coinductionCoordinate_single, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end TopRep
