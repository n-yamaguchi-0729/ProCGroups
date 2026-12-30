/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CochainRefinement
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.TupleDescent

/-!
# Finite stages of continuous cochains

Every continuous homogeneous cochain with discrete coefficients
comes from a cochain of some finite quotient with fixed coefficients.
The quotient may always be taken to refine a prescribed one.
This proves the finite quotient case of Ribes–Zalesskii, Lemma 6.5.4(a).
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

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]

/-- Every cochain with discrete coefficients comes from a finite quotient. -/
theorem exists_cochain_stage (n : ℕ) (c : (homogeneousCochains.{0, u, u} A).X n) :
    ∃ (U : OpenNormalSubgroup G)
      (b : (homogeneousCochains.{0, u, u} (coefficient A U)).X n),
      (cochainInflation A U).f n b = c := by
  let f := resolutionTupleHomeomorph G A (n + 1) c.val
  obtain ⟨U, hU⟩ := exists_tuple_factor f
  obtain ⟨z, hz, he⟩ := exists_descended_tuple A U f
    (homogeneousCochain_tuple_equivariant G A n c) hU
  refine ⟨U, homogeneousCochainOfTuple (GroupAt U) (coefficient A U) n z he, ?_⟩
  apply Subtype.ext
  apply (resolutionTupleHomeomorph G A (n + 1)).injective
  apply ContinuousMap.ext
  intro a
  rw [cochainInflation_tuple, homogeneousCochainOfTuple_apply]
  exact hz a

/-- The stage can be required to refine an arbitrary given finite quotient. -/
theorem exists_cochain_refinement (U : OpenNormalSubgroup G) (n : ℕ)
    (c : (homogeneousCochains.{0, u, u} A).X n) :
    ∃ (V : OpenNormalSubgroup G) (_ : V ≤ U)
      (b : (homogeneousCochains.{0, u, u} (coefficient A V)).X n),
      (cochainInflation A V).f n b = c := by
  obtain ⟨W, b, hb⟩ := exists_cochain_stage A n c
  let h : W ⊓ U ≤ W := inf_le_left
  exact ⟨W ⊓ U, inf_le_right, (cochainTransition A h).f n b,
    (cochainInflation_transition A h n b).trans hb⟩

end ContinuousCohomology.FiniteQuotient
