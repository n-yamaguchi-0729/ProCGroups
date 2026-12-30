/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.FreeProP

/-!
# Trivial second cohomology, projectivity and free pro-p groups

The coefficient object is the trivial discrete additive group of the
prime field, lifted to the universe of the group. Closed subgroups
inherit freeness because cohomological dimension cannot increase.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

open ClassFieldTower.Cohomology

/-- Freeness of a pro-p group is detected by its p-dimension alone. -/
theorem isFreeProP_iff_pDimension_le_one (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ pDimension G p ≤ 1 := by
  rw [isFreeProP_iff_dimension_le_one hG, dimension_eq_pDimension_of_proP hG]

/-- **Ribes–Zalesskii, Theorem 7.7.4(b) ⇔ (c).**
Vanishing in degree two with trivial prime-field coefficients detects
freeness with no finite generation assumption. -/
theorem isFreeProP_iff_h2_eq_zero (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ ∀ x : continuousCohomology 2 (trivialIntegralZModPLifted p G), x = 0 := by
  rw [isFreeProP_iff_dimension_le_one hG]
  simpa only [Nat.cast_one] using dimension_le_iff_trivial_of_proP hG 1

/-- A pro-p group is free precisely when it is projective among all
profinite groups. -/
theorem isFreeProP_iff_projective (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ HasWeakLiftingProperty G (proC allFinite) :=
  (isFreeProP_iff_dimension_le_one hG).trans dimension_le_one_iff_projective

/-- **Ribes–Zalesskii, Theorem 7.7.4.** The dimension bound, vanishing
of second cohomology, freeness and absolute projectivity are equivalent. -/
theorem freeProP_tfae (hG : HasPGroupOpenNormalBasis p G) :
    List.TFAE [pDimension G p ≤ 1,
      ∀ x : continuousCohomology 2 (trivialIntegralZModPLifted p G), x = 0,
      IsFreeProP G p, HasWeakLiftingProperty G (proC allFinite)] := by
  have hca := isFreeProP_iff_pDimension_le_one hG
  have hcb := isFreeProP_iff_h2_eq_zero hG
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨hca.symm.trans hcb, hcb.symm, isFreeProP_iff_projective hG, List.tfae_singleton _⟩

/-- **Ribes–Zalesskii, Corollary 7.7.5.** Every closed subgroup of
a free pro-p group is free pro-p. -/
theorem IsFreeProP.closedSubgroup (h : IsFreeProP G p)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    letI : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
    IsFreeProP H p := by
  have : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  have hp : HasPGroupOpenNormalBasis p H :=
    HasOpenNormalBasisInClass.of_isClosed_subgroup (pGroup p).isomClosed
      (pGroup_subgroupClosed p) h.proP H hH
  exact (isFreeProP_iff_dimension_le_one hp).mpr ((dimension_closedSubgroup_le H hH).trans
    ((isFreeProP_iff_dimension_le_one h.proP).mp h))

end ContinuousCohomology
