/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CochainInflation

/-!
# Compatibility of cochain inflation with refinement

At the level of cochains all comparison maps into the ambient
complex are injective, so the direct system identities follow
from compatibility with inflation.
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

variable [LocallyCompactSpace G] {U V W : OpenNormalSubgroup G}

/-- Refinement does not change the inflated cochain. -/
theorem cochainInflation_transition (h : V ≤ U) (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} (coefficient A U)).X n) :
    (cochainInflation A V).f n ((cochainTransition A h).f n c) =
      (cochainInflation A U).f n c := by
  apply Subtype.ext
  apply (resolutionTupleHomeomorph G A (n + 1)).injective
  apply ContinuousMap.ext
  intro a
  rw [cochainInflation_tuple, cochainInflation_tuple]
  exact congrArg Subtype.val
    (resolutionTupleHomeomorph_cochainsMap (GroupAt U) (coefficient A U) (coefficient A V)
      (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
      (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h)
      n c (tupleProjection V a))

/-- The transition from a quotient to itself is the identity on cochains. -/
theorem cochainTransition_self (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} (coefficient A U)).X n) :
    (cochainTransition A (le_refl U)).f n c = c :=
  cochainInflation_injective A U n (cochainInflation_transition A le_rfl n c)

/-- Composing two refinements is a single refinement on cochains. -/
theorem cochainTransition_comp (h : V ≤ U) (k : W ≤ V) (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} (coefficient A U)).X n) :
    (cochainTransition A k).f n ((cochainTransition A h).f n c) =
      (cochainTransition A (k.trans h)).f n c := by
  apply cochainInflation_injective A W n
  rw [cochainInflation_transition, cochainInflation_transition, cochainInflation_transition]

end ContinuousCohomology.FiniteQuotient
