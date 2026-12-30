/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CocycleCriteria
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CochainRefinement

/-!
# Inflation of continuous cocycles

The maps induced on genuine cocycles have the expected cochain
representatives. Cochain injectivity detects equality and ensures
that all transition identities persist on cocycles.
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

variable {U V W : OpenNormalSubgroup G}

/-- Inflation on cocycles via the quotient homomorphism and inclusion of invariants. -/
abbrev cocycleInflation (U : OpenNormalSubgroup G) (n : ℕ) :
    cocycles.{0, u, u} (coefficient A U) n ⟶ cocycles.{0, u, u} A n :=
  cocyclesMap.{0, u, u} (quotientMk (U : Subgroup G))
    (quotientInvariantsInclusion A (U : Subgroup G)) n

/-- Inflation of cocycles along a quotient refinement. -/
abbrev cocycleTransition (h : V ≤ U) (n : ℕ) :
    cocycles.{0, u, u} (coefficient A U) n ⟶ cocycles.{0, u, u} (coefficient A V) n :=
  cocyclesMap.{0, u, u} (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
    (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h) n

/-- An inflated cocycle is represented by the inflated cochain. -/
theorem iCycles_inflation (n : ℕ) (z : cocycles.{0, u, u} (coefficient A U) n) :
    (homogeneousCochains A).iCycles n (cocycleInflation A U n z) =
      (cochainInflation A U).f n ((homogeneousCochains (coefficient A U)).iCycles n z) :=
  cochainOfMappedCocycle _ _ _ _

/-- The cochain representative of a refined cocycle. -/
theorem iCycles_transition (h : V ≤ U) (n : ℕ)
    (z : cocycles.{0, u, u} (coefficient A U) n) :
    (homogeneousCochains (coefficient A V)).iCycles n (cocycleTransition A h n z) =
      (cochainTransition A h).f n ((homogeneousCochains (coefficient A U)).iCycles n z) :=
  cochainOfMappedCocycle _ _ _ _

variable [LocallyCompactSpace G]

/-- Compatibility with refinement on cocycles. -/
theorem cocycleInflation_transition (h : V ≤ U) (n : ℕ)
    (z : cocycles.{0, u, u} (coefficient A U) n) :
    cocycleInflation A V n (cocycleTransition A h n z) = cocycleInflation A U n z := by
  apply iCycles_injective
  rw [iCycles_inflation, iCycles_inflation, iCycles_transition, cochainInflation_transition]

/-- Identity on cocycles at one stage. -/
theorem cocycleTransition_self (n : ℕ) (z : cocycles.{0, u, u} (coefficient A U) n) :
    cocycleTransition A (le_refl U) n z = z := by
  apply iCycles_injective
  rw [iCycles_transition, cochainTransition_self]

/-- Compatibility of successive refinements on cocycles. -/
theorem cocycleTransition_comp (h : V ≤ U) (k : W ≤ V) (n : ℕ)
    (z : cocycles.{0, u, u} (coefficient A U) n) :
    cocycleTransition A k n (cocycleTransition A h n z) =
      cocycleTransition A (k.trans h) n z := by
  apply iCycles_injective
  rw [iCycles_transition, iCycles_transition, iCycles_transition, cochainTransition_comp]

end ContinuousCohomology.FiniteQuotient
