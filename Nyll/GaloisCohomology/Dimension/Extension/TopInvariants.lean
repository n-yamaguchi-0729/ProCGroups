/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.CentralObstruction
public import Nyll.GaloisCohomology.Dimension.Extension.Subadditivity
public import Nyll.GaloisCohomology.Dimension.TopDegree.TrivialAction

/-!
# Top degree on a pro-p quotient

First cohomology of the kernel is a quotient of the shifted fixed vectors.
Its nonzero top cohomology on G/K lifts to those vectors by right exactness.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime] (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))
  (hq : HasPGroupOpenNormalBasis p (G ⧸ K)) {m : ℕ} (hm : pDimension (G ⧸ K) p = ↑m)
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (he : ∀ a : A, p • a = 0)

include hK hq hm hA he

/-- Nonvanishing on the quotient in the first dimension shift. -/
theorem nontrivial_top_shifted_invariants
    (ht : Nontrivial (continuousCohomology 1 (res K.subtype A)))
    (hf : Finite (continuousCohomology 1 (res K.subtype A)) ∨
      ∃ hc : K ≤ Subgroup.center G, CentralActionTrivial K hc A 1) :
    Nontrivial (continuousCohomology m (quotientInvariants (coinducedQuotient ℤ G A) K)) := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  let B := quotientInvariants (coinducedQuotient ℤ G A) K
  let T := firstQuotient K A
  obtain ⟨e, _⟩ := exists_firstQuotient_equiv K hK A hA
  have : Nontrivial T := e.surjective.nontrivial
  have hB := quotientInvariants_action_continuous K (coinducedQuotient_action_continuous ℤ G A hA)
  have heB (b : B) : p • b = 0 :=
    Subtype.ext (coinducedQuotient_nsmul_eq_zero A he b.val)
  have heT (t : T) : p • t = 0 := by
    obtain ⟨b, rfl⟩ := firstProjection_surjective K A t
    rw [← map_nsmul, heB, map_zero]
  have hd := (dimension_eq_pDimension_of_proP hq).trans hm
  have : Nontrivial (continuousCohomology m T) := by
    rcases hf with h | ⟨hc, h⟩
    · have : Finite T := Finite.of_injective _ e.injective
      exact nontrivial_top_of_proP hq hd T (firstQuotient_action_continuous K A hA)
        (primaryComponent_eq_top_of_annihilator heT)
    · exact nontrivial_top_of_trivial_action hq hd T (firstQuotient_trivial K hK A hA hc h) heT
  exact (surjective_top_map_of_primary hm.le (firstProjection K A) (firstProjection_surjective K A)
    hB (primaryComponent_eq_top_of_annihilator heB)).nontrivial

end ContinuousCohomology
