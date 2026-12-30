/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.FixedVectorMaps
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.TupleFactorization
public import Nyll.GaloisCohomology.Topology.ContinuousCochainTuples

/-!
# Inflation of cochains from finite quotients

For an open normal subgroup `U`, use the quotient `G/U` and its
representation on the fixed vectors. Projection of vertices and
inclusion of fixed vectors give the cochain inflation map.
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

/-- The action of a finite quotient on its fixed coefficient submodule. -/
abbrev coefficient (U : OpenNormalSubgroup G) : TopRep.{u} ℤ (GroupAt U) :=
  quotientInvariants A (U : Subgroup G)

/-- The cochain map inflating from a finite quotient. -/
abbrev cochainInflation (U : OpenNormalSubgroup G) :
    homogeneousCochains.{0, u, u} (coefficient A U) ⟶ homogeneousCochains.{0, u, u} A :=
  cochainsMap.{0, u, u} (quotientMk (U : Subgroup G))
    (quotientInvariantsInclusion A (U : Subgroup G))

/-- Inflation from one quotient to a refinement. -/
abbrev cochainTransition {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    homogeneousCochains.{0, u, u} (coefficient A U) ⟶
      homogeneousCochains.{0, u, u} (coefficient A V) :=
  cochainsMap.{0, u, u} (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
    (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h)

variable [LocallyCompactSpace G] (U : OpenNormalSubgroup G) (n : ℕ)

/-- Inflation on homogeneous tuples projects each vertex. -/
theorem cochainInflation_tuple (w : (homogeneousCochains.{0, u, u} (coefficient A U)).X n)
    (a : Fin (n + 1) → G) :
    resolutionTupleHomeomorph G A (n + 1) (((cochainInflation A U).f n) w).val a =
      (resolutionTupleHomeomorph (GroupAt U) (coefficient A U) (n + 1) w.val
        (tupleProjection U a)).val :=
  resolutionTupleHomeomorph_cochainsMap (GroupAt U) (coefficient A U) A
    (quotientMk (U : Subgroup G)) (quotientInvariantsInclusion A (U : Subgroup G)) n w a

/-- The cochain inflation map is injective, by lifting the vertices. -/
theorem cochainInflation_injective :
    Function.Injective ((cochainInflation A U).f n) := by
  intro v w h
  apply Subtype.ext
  apply (resolutionTupleHomeomorph (GroupAt U) (coefficient A U) (n + 1)).injective
  apply ContinuousMap.ext
  intro a
  obtain ⟨b, rfl⟩ := tupleProjection_surjective U _ a
  apply Subtype.ext
  rw [← cochainInflation_tuple, ← cochainInflation_tuple, h]

end ContinuousCohomology.FiniteQuotient
