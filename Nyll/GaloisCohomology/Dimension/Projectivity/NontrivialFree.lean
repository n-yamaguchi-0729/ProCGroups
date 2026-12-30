/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.FreeCriterion
public import Nyll.GaloisCohomology.Dimension.DimensionZero

/-!
# Exact dimension of a nontrivial free pro-p group

A nonidentity element survives in a finite p-group quotient, ruling
out dimension zero. This isolates the empty basis case in the
dimension criterion.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]

omit [TotallyDisconnectedSpace G] in
/-- A nontrivial pro-p group has positive p-dimension. -/
theorem pDimension_pos_of_nontrivial_proP [Nontrivial G] (hG : HasPGroupOpenNormalBasis p G) :
    0 < pDimension G p := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨U, hu⟩ := HasOpenNormalBasisInClass.exists_openNormalSubgroupInClass_not_mem hG hx
  apply pDimension_pos_of_mem_primeSupport
  refine mem_primeSupport_order_iff.mpr ⟨Fact.out, U.val,
    U.property.2.card_eq_or_dvd.resolve_left ?_⟩
  intro he
  have hs := (Nat.card_eq_one_iff_unique.mp he).1
  exact hu ((QuotientGroup.eq_one_iff (N := (U.val : Subgroup G)) x).mp (hs.elim _ _))

/-- For a nontrivial pro-p group freeness is equivalent to
cohomological dimension exactly one. -/
theorem isFreeProP_iff_dimension_eq_one [Nontrivial G] (hG : HasPGroupOpenNormalBasis p G) :
    IsFreeProP G p ↔ dimension G = 1 := by
  rw [isFreeProP_iff_dimension_le_one hG, dimension_eq_pDimension_of_proP hG]
  exact ⟨fun h ↦ le_antisymm h (Order.one_le_iff_pos.mpr
    (pDimension_pos_of_nontrivial_proP hG)), fun h ↦ h.le⟩

end ContinuousCohomology
