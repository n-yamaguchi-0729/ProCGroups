/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.CanonicalHom

/-!
# The full pro-C topology on an abstract group

The topology induced from the completion has exactly the prescribed
quotient kernels as its open normal subgroups. This also handles the
case when the map to the completion is not injective.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G]

/-- The full pro-`C` topology. The neighborhood basis and open subgroup
criteria below identify it with the group topology of §3.1. -/
abbrev proCTopology (G : Type u) [Group G] : TopologicalSpace G :=
  TopologicalSpace.induced (canonicalHom hC G) inferInstance

/-- The induced topology is a group topology. -/
theorem proCTopology_isTopologicalGroup (G : Type u) [Group G] :
    @IsTopologicalGroup G (proCTopology hC G) _ :=
  isTopologicalGroup_induced (canonicalHom hC G)

/-- Pullback of an open normal subgroup of the completion gives an
admissible quotient kernel of the original group. -/
theorem contains_comap_openNormal (U : OpenNormalSubgroup (proCCompletion C hC G)) :
    hC.quotients.contains (U.toSubgroup.comap (canonicalHom hC G)) := by
  let q := OpenNormalSubgroup.quotientProj U
  let f := q.toMonoidHom.comp (canonicalHom hC G)
  have hs : Function.Surjective f := denseRange_discrete.mp
    ((OpenNormalSubgroup.quotientProj_surjective U).denseRange.comp
      (denseRange_canonicalHom hC G) q.continuous)
  have he : f.ker = U.toSubgroup.comap (canonicalHom hC G) := by
    ext x
    exact OpenNormalSubgroup.quotientProj_eq_one_iff (U := U)
  rw [← he]
  exact ⟨inferInstance, C.mem_of_mulEquiv
    (QuotientGroup.quotientKerEquivOfSurjective f hs).symm
    (HasOpenNormalBasisInClass.quotient_mem hC (proCCompletion C hC G).property U)⟩

/-- Every admissible quotient kernel is the pullback of an open normal
subgroup of the completion. -/
theorem exists_comap_openNormal {N : Subgroup G} (hn : hC.quotients.contains N) :
    ∃ U : OpenNormalSubgroup (proCCompletion C hC G),
      U.toSubgroup.comap (canonicalHom hC G) = N := by
  obtain ⟨_, hn⟩ := hn
  let : TopologicalSpace (G ⧸ N) := ⊥
  have : DiscreteTopology (G ⧸ N) := ⟨rfl⟩
  obtain ⟨F, ⟨_, hf⟩, _⟩ := existsUnique_lift_of_surjective hC hn
    (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  refine ⟨OpenNormalSubgroup.ker F, ?_⟩
  ext x
  change F (canonicalHom hC G x) = 1 ↔ x ∈ N
  rw [hf, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

open scoped Topology

/-- The normal subgroups with quotient in `C` form a neighborhood
basis of the identity for the induced topology. -/
theorem proCTopology_basis (G : Type u) [Group G] :
    letI := proCTopology hC G
    (𝓝 (1 : G)).HasBasis (fun N : Subgroup G ↦ hC.quotients.contains N)
      (fun N ↦ (N : Set G)) := by
  let := proCTopology hC G
  refine ⟨fun W ↦ ⟨?_, ?_⟩⟩
  · intro hw
    obtain ⟨V, hvw, hv, h1⟩ := mem_nhds_iff.mp hw
    obtain ⟨T, ht, rfl⟩ := isOpen_induced_iff.mp hv
    have ht1 : (1 : proCCompletion C hC G) ∈ T := by
      rw [← map_one (canonicalHom hC G)]
      exact h1
    obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one ht ht1
    exact ⟨_, contains_comap_openNormal hC U, fun _ hx ↦ hvw (hu hx)⟩
  · rintro ⟨N, hn, hnw⟩
    obtain ⟨U, rfl⟩ := exists_comap_openNormal hC hn
    have ho : IsOpen (↑(U.toSubgroup.comap (canonicalHom hC G)) : Set G) :=
      (openNormalSubgroup_isOpen U).preimage continuous_induced_dom
    exact Filter.mem_of_superset (ho.mem_nhds (Subgroup.one_mem _)) hnw

/-- The topological and algebraic descriptions of open subgroups coincide. -/
theorem isOpen_proCTopology_iff (K : Subgroup G) :
    @IsOpen G (proCTopology hC G) (K : Set G) ↔ hC.quotients.IsOpenSubgroup K := by
  let := proCTopology hC G
  have := proCTopology_isTopologicalGroup hC G
  rw [show hC.quotients.IsOpenSubgroup K ↔ (K : Set G) ∈ 𝓝 (1 : G) from
    (proCTopology_basis hC G).mem_iff.symm]
  exact ⟨fun ho ↦ ho.mem_nhds K.one_mem, fun h ↦ K.isOpen_of_mem_nhds h⟩

end ProCGroups.Completion
