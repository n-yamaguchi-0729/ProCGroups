/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients

/-!
# Conjugation and inclusion on primary abelianizations

A closed normal subgroup inherits conjugation on its maximal abelian pro-ℓ quotient.
Inclusion into the ambient group induces a map on these quotients.
-/

@[expose] public section

noncomputable section

namespace AbFaithfulness

open ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement

universe u

/-- The ℓ-primary factor of the topological abelianization of `D`.
For a profinite abelian group this maximal pro-ℓ quotient is its usual
ℓ-primary component. Mathlib's `CommGroup.primaryComponent` is instead
the subgroup of elements of finite ℓ-power order. -/
abbrev PrimaryAbelianization (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) :=
  TopologicalAbelianization D ⧸
    proCResidualCore (ProCGroups.FiniteGroupClass.pGroup ℓ)
      (TopologicalAbelianization D)

/-- The ℓ-primary factor of the ambient group's abelianization. -/
abbrev GroupPrimaryAbelianization (ℓ : ℕ) [Fact ℓ.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  TopologicalAbelianization G ⧸
    proCResidualCore (ProCGroups.FiniteGroupClass.pGroup ℓ)
      (TopologicalAbelianization G)

/-- The map on topological abelianizations induced by the actual inclusion
of `D` into `G`. -/
def abelianizationInclusion
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) :
    TopologicalAbelianization D →ₜ* TopologicalAbelianization G :=
  TopologicalAbelianization.map
    { toMonoidHom := D.subtype
      continuous_toFun := continuous_subtype_val }

/-- The natural homomorphism on ℓ-primary abelianizations induced by inclusion. -/
noncomputable def primaryInclusionMap (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (D : Subgroup G) (hDclosed : IsClosed (D : Set G)) :
    PrimaryAbelianization ℓ D →ₜ* GroupPrimaryAbelianization ℓ G := by
  letI : CompactSpace D := hDclosed.isClosedEmbedding_subtypeVal.compactSpace
  let f := abelianizationInclusion D
  have hmap := map_proCResidualCore_le_of_continuousMonoidHom
    (C := ProCGroups.FiniteGroupClass.pGroup ℓ)
    (ProCGroups.FiniteGroupClass.pGroup_hereditary ℓ) f
  exact ProCGroups.QuotientGroup.mapContinuousMonoidHom f (Subgroup.map_le_iff_le_comap.mp hmap)

/-- Conjugation by `g` induces the canonical map on the ℓ-primary factor. -/
noncomputable def primaryConjugationMap (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [D.Normal] (hDclosed : IsClosed (D : Set G))
    [CompactSpace G] (g : G) :
    PrimaryAbelianization ℓ D →ₜ* PrimaryAbelianization ℓ D := by
  letI : CompactSpace D := hDclosed.isClosedEmbedding_subtypeVal.compactSpace
  let e := conjugationTopologicalAbelianizationContinuousAut D g
  let f : TopologicalAbelianization D →ₜ* TopologicalAbelianization D :=
    { toMonoidHom := e.toMulEquiv.toMonoidHom
      continuous_toFun := e.continuous_toFun }
  have hmap := map_proCResidualCore_le_of_continuousMonoidHom
    (C := ProCGroups.FiniteGroupClass.pGroup ℓ)
    (ProCGroups.FiniteGroupClass.pGroup_hereditary ℓ) f
  exact ProCGroups.QuotientGroup.mapContinuousMonoidHom f (Subgroup.map_le_iff_le_comap.mp hmap)

/-- Elements of the ℓ-primary abelianization fixed by a subgroup. -/
def primaryFixedSubgroup (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (D : Subgroup G) [D.Normal]
    (hDclosed : IsClosed (D : Set G)) (H : Subgroup G) :
    Subgroup (PrimaryAbelianization ℓ D) where
  carrier := {a | ∀ h : H, primaryConjugationMap ℓ D hDclosed (h : G) a = a}
  one_mem' := by intro h; exact map_one _
  mul_mem' := by
    intro x y hx hy h
    rw [map_mul, hx h, hy h]
  inv_mem' := by
    intro x hx h
    rw [map_inv, hx h]

/-- The closed commutator subgroup `[D,D]`, as a subgroup of the ambient
group. -/
abbrev relativeDerived
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) : Subgroup G :=
  closedDerivedSeries (G := G) D 1

instance relativeDerived_normal
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [D.Normal] : (relativeDerived D).Normal := by
  change (⁅D, D⁆.topologicalClosure).Normal
  exact Subgroup.is_normal_topologicalClosure ⁅D, D⁆

/-- The actual quotient `G/[D,D]`. -/
abbrev RelativeDerivedQuotient
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [D.Normal] :=
  G ⧸ relativeDerived D

end AbFaithfulness
