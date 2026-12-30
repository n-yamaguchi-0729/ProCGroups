/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedAcyclic
public import Nyll.GaloisCohomology.Dimension.Extension.FixedLifting
public import Nyll.GaloisCohomology.Dimension.Extension.FixedSequence
public import Nyll.GaloisCohomology.Dimension.Extension.RestrictedSequence

/-!
# Coinduction sequences on a normal subgroup and on its quotient

Vanishing of first cohomology on the subgroup is precisely what makes
the fixed-vector projection surjective. The resulting sequence gives a
second dimension shift, now on the quotient group.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable (K : Subgroup G) (hK : IsClosed (K : Set G))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hK hA

/-- Restriction to a closed subgroup still gives a dimension shift. -/
theorem res_coinducedQuotient_vanishing_iff (i : ℕ) :
    (∀ x : continuousCohomology (i + 2) (res K.subtype A), x = 0) ↔
      ∀ y : continuousCohomology (i + 1) (res K.subtype (coinducedQuotient ℤ G A)), y = 0 := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  exact vanishing_succ_iff_of_acyclic (restrictedCoinducedSequence K A)
    (restrictedCoinducedSequence_shortExact K A hA) (i + 1)
    (res_coinduced_eq_zero K hK A i) (res_coinduced_eq_zero K hK A (i + 1))

variable [K.Normal]

/-- The projection on subgroup invariants is surjective precisely when
the subgroup has vanishing first cohomology in the original coefficients. -/
theorem res_vanishing_one_iff :
    (∀ x : continuousCohomology 1 (res K.subtype A), x = 0) ↔
      Function.Surjective (quotientInvariantsMap K (coinducedCoefficientShortComplex G A).g) := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  exact vanishing_one_iff_invariants_surjective (restrictedCoinducedSequence K A)
    (restrictedCoinducedSequence_shortExact K A hA) (res_coinduced_eq_zero K hK A 0)

/-- The coinduced coefficient sequence on the quotient group is exact
when the first cohomology on the kernel vanishes. -/
theorem coinduced_quotientInvariants_shortExact
    (h : ∀ x : continuousCohomology 1 (res K.subtype A), x = 0) :
    ((quotientInvariantsSequence K (coinducedCoefficientShortComplex G A)).map
      (continuousModuleComplexFunctor (G ⧸ K))).ShortExact := by
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  let S := coinducedCoefficientShortComplex G A
  have : DiscreteTopology S.X₂ := coinduced_discreteTopology G A
  have : DiscreteTopology S.X₃ := coinducedQuotient_discrete ℤ G A
  apply quotientInvariantsSequence_shortExact K S
  · exact fun _ _ he ↦ congrArg (fun f : C(G, A) ↦ f 1) he
  · exact (res_vanishing_one_iff K hK A hA).mp h
  · exact fun f hf ↦ (coinducedQuotientProjection_eq_zero_iff ℤ G A f).mp hf
  · exact hA
  · exact coinduced_action_continuous G A hA

end ContinuousCohomology
