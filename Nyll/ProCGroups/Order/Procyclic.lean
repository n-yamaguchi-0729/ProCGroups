/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.Procyclic
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-!
# Procyclic groups

The cyclic quotient basis used throughout NYLL is equivalent to having
one topological generator. We use the compactness construction of that
generator from the finite quotients. This also shows that every procyclic
group is commutative and that the property passes to closed subgroups
and continuous images.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass Generation ProC ProC.OpenNormalSubgroup

/-- Every subgroup of a finite cyclic group is finite cyclic. -/
theorem FiniteGroupClass.cyclic_subgroupClosed : SubgroupClosed cyclic := by
  intro G _ H h
  obtain ⟨hf, hc⟩ := h
  exact ⟨inferInstance, isCyclic_of_injective H.subtype H.subtype_injective⟩

namespace ProC.HasCyclicOpenNormalBasis

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A cyclic quotient basis forces every open normal quotient to be cyclic. -/
theorem quotient_isCyclic (hG : HasCyclicOpenNormalBasis G) (U : OpenNormalSubgroup G) :
    IsCyclic (G ⧸ (U : Subgroup G)) := by
  obtain ⟨V, hv, _, hc⟩ := hG _ (openNormalSubgroup_isOpen U) (Subgroup.one_mem _)
  have h : (V : Subgroup G) ≤ U := hv
  exact isCyclic_of_surjective (transition h) (transition_surjective h)

/-- Every closed subgroup of a procyclic group is procyclic. -/
theorem of_isClosed (hG : HasCyclicOpenNormalBasis G) {K : Subgroup G}
    (hc : IsClosed (K : Set G)) : HasCyclicOpenNormalBasis K :=
  HasOpenNormalBasisInClass.of_closedSubgroup cyclic_isomClosed cyclic_subgroupClosed hG
    (⟨K, hc⟩ : ClosedSubgroup G)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A procyclic group admits a single topological generator. -/
theorem exists_generator (hG : HasCyclicOpenNormalBasis G) :
    ∃ g : G, TopologicallyGenerates ({g} : Set G) :=
  exists_topologicallyGenerates_singleton_of_cyclic_quotients hG.quotient_isCyclic

/-- A profinite group is procyclic if and only if it has one topological generator. -/
theorem iff_exists_generator [T2Space G] :
    HasCyclicOpenNormalBasis G ↔ ∃ g : G, TopologicallyGenerates ({g} : Set G) :=
  ⟨exists_generator, fun ⟨_, h⟩ ↦ hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton h⟩

/-- Every procyclic profinite group is abelian. -/
theorem isMulCommutative [T2Space G] (hG : HasCyclicOpenNormalBasis G) : IsMulCommutative G := by
  apply isMulCommutative_iff.mpr
  intro x y
  apply eq_of_forall_quotientProj_eq
  intro U
  have := hG.quotient_isCyclic U
  rw [map_mul, map_mul]
  exact isMulCommutative_iff.mp IsCyclic.isMulCommutative _ _

/-- Continuous quotients of procyclic groups are procyclic. -/
theorem of_surjective {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hG : HasCyclicOpenNormalBasis G) (f : G →ₜ* H) (hf : Function.Surjective f) :
    HasCyclicOpenNormalBasis H := by
  obtain ⟨g, hg⟩ := hG.exists_generator
  have he := topologicallyGenerates_image_of_continuousMonoidHom_surjective f hf hg
  rw [Set.image_singleton] at he
  exact hasCyclicOpenNormalBasis_of_topologicallyGenerates_singleton he

/-- The quotient by a closed normal subgroup of a procyclic group is procyclic. -/
theorem quotient [T2Space G] (hG : HasCyclicOpenNormalBasis G)
    {K : Subgroup G} [K.Normal] (hc : IsClosed (K : Set G)) :
    HasCyclicOpenNormalBasis (G ⧸ K) := by
  have : IsClosed (K : Set G) := hc
  have := totallyDisconnectedSpace_quotient_closedNormal K hc
  exact hG.of_surjective (ContinuousMonoidHom.quotientMk K) (QuotientGroup.mk'_surjective K)

end ProC.HasCyclicOpenNormalBasis
end ProCGroups
