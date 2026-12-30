/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CochainDescent
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CocycleInflation

/-!
# Finite-quotient representatives of continuous cocycles

Inflation detects closedness. Every discrete-valued cocycle therefore
comes from a finite quotient. The same argument applied to a primitive
gives a finite refinement at which a class vanishes.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

open CategoryTheory ContRepresentation TopRep
open ProCGroups.Categorical (quotientMapOfLECont)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable (A : TopRep.{u} ℤ G)

/-- Inflation commutes with the cochain differential. -/
theorem inflation_d (U : OpenNormalSubgroup G) (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} (coefficient A U)).X n) :
    (homogeneousCochains A).d n (n + 1) ((cochainInflation A U).f n c) =
      (cochainInflation A U).f (n + 1)
        ((homogeneousCochains (coefficient A U)).d n (n + 1) c) :=
  ConcreteCategory.congr_hom ((cochainInflation A U).comm n (n + 1)) c

/-- Inflation of a cochain is closed exactly when the cochain itself is closed. -/
theorem inflation_closed_iff [LocallyCompactSpace G] (U : OpenNormalSubgroup G) (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} (coefficient A U)).X n) :
    (homogeneousCochains A).d n (n + 1) ((cochainInflation A U).f n c) = 0 ↔
      (homogeneousCochains (coefficient A U)).d n (n + 1) c = 0 := by
  rw [inflation_d]
  exact (cochainInflation_injective A U (n + 1)).eq_iff' (map_zero _)

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]

/-- Every continuous cocycle comes from a cocycle of a finite quotient. -/
theorem exists_cocycle_stage (n : ℕ) (z : cocycles.{0, u, u} A n) :
    ∃ (U : OpenNormalSubgroup G) (w : cocycles.{0, u, u} (coefficient A U) n),
      cocycleInflation A U n w = z := by
  obtain ⟨U, b, hb⟩ := exists_cochain_stage A n ((homogeneousCochains A).iCycles n z)
  have hc : (homogeneousCochains (coefficient A U)).d n (n + 1) b = 0 := by
    rw [← inflation_closed_iff A U n b, hb, iCycles_closed]
  refine ⟨U, cocycleOfClosed (coefficient A U) n b hc, ?_⟩
  apply iCycles_injective
  rw [iCycles_inflation, iCycles_cocycleOfClosed, hb]

/-- An ambient primitive of a finite-stage cocycle descends after refinement. -/
theorem exists_primitive_refinement (U : OpenNormalSubgroup G) (n : ℕ)
    (z : cocycles.{0, u, u} (coefficient A U) (n + 1))
    (c : (homogeneousCochains A).X n)
    (hc : (homogeneousCochains A).d n (n + 1) c =
      (homogeneousCochains A).iCycles (n + 1) (cocycleInflation A U (n + 1) z)) :
    ∃ (V : OpenNormalSubgroup G) (h : V ≤ U)
      (b : (homogeneousCochains.{0, u, u} (coefficient A V)).X n),
      (homogeneousCochains (coefficient A V)).d n (n + 1) b =
        (homogeneousCochains (coefficient A V)).iCycles (n + 1)
          (cocycleTransition A h (n + 1) z) := by
  obtain ⟨V, h, b, hb⟩ := exists_cochain_refinement A U n c
  refine ⟨V, h, b, ?_⟩
  apply cochainInflation_injective A V (n + 1)
  rw [← inflation_d, hb, hc, iCycles_inflation, iCycles_transition, cochainInflation_transition]

end ContinuousCohomology.FiniteQuotient
