/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.RestrictionByCoinduction
public import Nyll.GaloisCohomology.Dimension.OpenEquivariance
public import Nyll.GaloisCohomology.Dimension.FiniteSupport
public import Nyll.GaloisCohomology.Dimension.TrivialGroup
public import Mathlib.GroupTheory.Torsion

/-!
# Detecting vanishing on an open overgroup

A primitive for the class obtained via coinduction involves only finitely
many coinduced functions. These functions are equivariant for a common
open overgroup of the given closed subgroup.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hA

/-- A positive-degree class vanishing on a closed subgroup vanishes on some
open subgroup containing it. -/
theorem exists_open_restriction_eq_zero (H : Subgroup G) (hH : IsClosed (H : Set G))
    (n : ℕ) (x : continuousCohomology (n + 1) A)
    (hx : subgroupRestriction H A (n + 1) x = 0) :
    ∃ U : OpenSubgroup G, H ≤ U.toSubgroup ∧ subgroupRestriction U.toSubgroup A (n + 1) x = 0 := by
  have hd : DiscreteTopology (res H.subtype A) := inferInstanceAs (DiscreteTopology A)
  have := subgroupCoinduced_discrete H (res H.subtype A)
  have hy := (map_coinductionUnit_eq_zero_iff H A hA hH _ _).mpr hx
  obtain ⟨s, hs, hw⟩ := exists_finite_support_of_map_eq_zero (coinductionUnit H A hA) n x hy
  obtain ⟨U, hU, hu⟩ := exists_open_coinduced_preimages A H hA s hs
  refine ⟨U, hU, (map_coinductionUnit_eq_zero_iff U.toSubgroup A hA U.isClosed _ x).mp ?_⟩
  exact hw (coinducedRestriction U.toSubgroup A) (coinducedInclusion A hU)
    (coinducedInclusion_injective A hU)
    (subgroupCoinduced_action_continuous U.toSubgroup (res U.toSubgroup.subtype A))
    hu (coinductionUnit U.toSubgroup A hA) (coinductionUnit_inclusion A hA hU)

/-- Every positive-degree class in discrete coefficients vanishes on an open subgroup. -/
theorem exists_open_subgroup_killing (n : ℕ) (x : continuousCohomology (n + 1) A) :
    ∃ U : OpenSubgroup G, subgroupRestriction U.toSubgroup A (n + 1) x = 0 := by
  have h : IsClosed ((⊥ : Subgroup G) : Set G) := isClosed_singleton
  have : CompactSpace (⊥ : Subgroup G) := h.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨U, _, hu⟩ := exists_open_restriction_eq_zero A hA ⊥ h n x
    (eq_zero_of_subsingleton_group _ n _)
  exact ⟨U, hu⟩

/-- Even for nontorsion discrete coefficients, positive continuous cohomology is torsion. -/
theorem isAddTorsion_succ (n : ℕ) : IsAddTorsion (continuousCohomology (n + 1) A) := by
  intro x
  obtain ⟨U, hU⟩ := exists_open_subgroup_killing A hA n x
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨U.toSubgroup.index, U.toSubgroup.index_pos,
    index_smul_eq_zero_of_restriction U.toSubgroup A hA U.isClosed _ x hU⟩

end ContinuousCohomology
