/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.QuotientSequence
public import Nyll.GaloisCohomology.Topology.InvariantCoefficientExactness

/-!
# A discrete model of first cohomology of the kernel

Take the cokernel of the map on fixed vectors in the coinduced coefficient
sequence. It carries the quotient action before any identification with
continuous cohomology.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] (K : Subgroup G) [K.Normal]
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]

/-- The natural map on fixed vectors from coinduced functions to classes modulo constants. -/
abbrev fixedProjection :
    quotientInvariants A.coind₁ K ⟶ quotientInvariants (coinducedQuotient ℤ G A) K :=
  quotientInvariantsMap K (coinducedCoefficientShortComplex G A).g

/-- The obstruction module for lifting a K-invariant class modulo constants. -/
def firstQuotient : TopRep.{u} ℤ (G ⧸ K) :=
  invariantCoefficientQuotient ℤ (G ⧸ K) _ _
    (coefficientMapRange_invariant ℤ (G ⧸ K) _ _ (fixedProjection K A))

instance : DiscreteTopology (firstQuotient K A) :=
  invariantCoefficientQuotient_discrete ℤ (G ⧸ K) _ _ _

/-- The quotient map realizing a fixed class as a cohomological obstruction. -/
def firstProjection : quotientInvariants (coinducedQuotient ℤ G A) K ⟶ firstQuotient K A :=
  invariantCoefficientQuotientProjection ℤ (G ⧸ K) _ _
    (coefficientMapRange_invariant ℤ (G ⧸ K) _ _ (fixedProjection K A))

/-- Each obstruction has an invariant representative. -/
theorem firstProjection_surjective : Function.Surjective (firstProjection K A) :=
  invariantCoefficientQuotientProjection_surjective ℤ (G ⧸ K) _ _
    (coefficientMapRange_invariant ℤ (G ⧸ K) _ _ (fixedProjection K A))

/-- The obstruction vanishes exactly on fixed classes admitting a fixed lift. -/
theorem firstProjection_eq_zero_iff (x : quotientInvariants (coinducedQuotient ℤ G A) K) :
    firstProjection K A x = 0 ↔ ∃ y, fixedProjection K A y = x :=
  invariantCoefficientQuotientProjection_eq_zero_iff ℤ (G ⧸ K) _ _
    (coefficientMapRange_invariant ℤ (G ⧸ K) _ _ (fixedProjection K A)) x

/-- The quotient action on the obstruction module remains jointly continuous. -/
theorem firstQuotient_action_continuous
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    Continuous (fun t : (G ⧸ K) × firstQuotient K A ↦ (firstQuotient K A).ρ t.1 t.2) := by
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  exact invariantCoefficientQuotient_action_continuous ℤ (G ⧸ K) _ _
    (coefficientMapRange_invariant ℤ (G ⧸ K) _ _ (fixedProjection K A))
    (quotientInvariants_action_continuous K (coinducedQuotient_action_continuous ℤ G A hA))

end TopRep
