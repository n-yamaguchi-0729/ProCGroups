/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CocycleInflation

/-!
# The directed family of finite-quotient cohomology groups

The transition homomorphisms are inflation maps. They respect
composition and are compatible with inflation into continuous
cohomology of the original group (Ribes–Zalesskii, §6.5).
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

variable (n : ℕ) {U V W : OpenNormalSubgroup G}

/-- The cohomology of the quotient acting on fixed vectors, as an abelian group. -/
abbrev Stage (U : OpenNormalSubgroup G) : Type u :=
  continuousCohomology.{0, u, u} n (coefficient A U)

/-- Inflation from a finite quotient to the ambient group. -/
def inflation (U : OpenNormalSubgroup G) :
    Stage A n U →+ continuousCohomology.{0, u, u} n A :=
  (map.{0, u, u} (quotientMk (U : Subgroup G))
    (quotientInvariantsInclusion A (U : Subgroup G)) n).hom.toLinearMap.toAddMonoidHom

/-- The transition from one finite quotient to a refinement. -/
def transition (h : V ≤ U) : Stage A n U →+ Stage A n V :=
  (map.{0, u, u} (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
    (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h)
    n).hom.toLinearMap.toAddMonoidHom

/-- The image of a class under inflation is represented by its inflated cocycle. -/
theorem inflation_π (z : cocycles.{0, u, u} (coefficient A U) n) :
    inflation A n U (π.{0, u, u} (coefficient A U) n z) =
      π.{0, u, u} A n (cocycleInflation A U n z) :=
  ConcreteCategory.congr_hom (π_map.{0, u, u} (quotientMk (U : Subgroup G))
    (quotientInvariantsInclusion A (U : Subgroup G)) n) z

/-- The representative of the transition is given by cocycle refinement. -/
theorem transition_π (h : V ≤ U) (z : cocycles.{0, u, u} (coefficient A U) n) :
    transition A n h (π.{0, u, u} (coefficient A U) n z) =
      π.{0, u, u} (coefficient A V) n (cocycleTransition A h n z) :=
  ConcreteCategory.congr_hom (π_map.{0, u, u}
    (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
    (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h) n) z

variable [LocallyCompactSpace G]

/-- Inflation is compatible with refinement. -/
theorem inflation_transition (h : V ≤ U) (x : Stage A n U) :
    inflation A n V (transition A n h x) = inflation A n U x := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (coefficient A U) n x
  rw [transition_π, inflation_π, inflation_π, cocycleInflation_transition]

/-- Refinement by the same quotient induces the identity on cohomology. -/
theorem transition_self (x : Stage A n U) : transition A n (le_refl U) x = x := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (coefficient A U) n x
  rw [transition_π, cocycleTransition_self]

/-- The transitions compose along refinement chains. -/
theorem transition_comp (h : V ≤ U) (k : W ≤ V) (x : Stage A n U) :
    transition A n k (transition A n h x) = transition A n (k.trans h) x := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (coefficient A U) n x
  rw [transition_π, transition_π, transition_π, cocycleTransition_comp]

end ContinuousCohomology.FiniteQuotient
