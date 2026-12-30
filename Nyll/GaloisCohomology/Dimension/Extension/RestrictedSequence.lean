/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCoinducedDimensionShift
public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift

/-!
# Restricting the coinduced coefficient sequence

Restriction keeps the original underlying maps even though the middle
coefficient is a function space on the ambient group.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] (K : Subgroup G)
variable (A : TopRep.{u} ℤ G) [DiscreteTopology A]

/-- Restrict the canonical sequence to a subgroup. -/
def restrictedCoinducedSequence : ShortComplex (TopRep.{u} ℤ K) := by
  let S := coinducedCoefficientShortComplex G A
  exact ShortComplex.mk ((resFunctor K.subtype).map S.f) ((resFunctor K.subtype).map S.g)
    (by
      apply ConcreteCategory.hom_ext
      intro a
      exact ConcreteCategory.congr_hom S.zero a)

/-- Restriction gives a short exact sequence of continuous cochain complexes. -/
theorem restrictedCoinducedSequence_shortExact [LocallyCompactSpace K]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    ((restrictedCoinducedSequence K A).map (continuousModuleComplexFunctor K)).ShortExact := by
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  let S := restrictedCoinducedSequence K A
  have : DiscreteTopology S.X₂ := coinduced_discreteTopology G A
  have : DiscreteTopology S.X₃ := coinducedQuotient_discrete ℤ G A
  apply continuousModuleComplex_shortExact K S
  · exact fun _ _ h ↦ congrArg (fun f : C(G, A) ↦ f 1) h
  · exact coinducedQuotientProjection_surjective ℤ G A
  · exact fun f hf ↦ (coinducedQuotientProjection_eq_zero_iff ℤ G A f).mp hf
  · exact hA.comp (continuous_subtypeVal.prodMap continuous_id)
  · exact (coinduced_action_continuous G A hA).comp (continuous_subtypeVal.prodMap continuous_id)

end TopRep
