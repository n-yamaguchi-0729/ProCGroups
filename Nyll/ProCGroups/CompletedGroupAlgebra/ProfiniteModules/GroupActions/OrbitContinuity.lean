/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.AlgebraAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.UniformAction

/-!
# Joint continuity of the completed action

By compactness the group sends a common neighborhood of zero into a
given open coefficient submodule. Density and closedness make the same
neighborhood work for all elements of the completed algebra.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

namespace HasExtendedOrbits

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M] [DistribMulAction G M]
variable (h : HasExtendedOrbits R G M)

/-- If a group orbit lies in a closed coefficient submodule then so does
its entire extended orbit. -/
theorem orbit_mem {N : Submodule R M} (hc : IsClosed (N : Set M)) {x : M}
    (hg : ∀ g : G, g • x ∈ N) (a : CompletedGroupAlgebraCarrier R G) : h.orbit x a ∈ N := by
  apply completedGroupAlgebra_induction_closed R G (fun b ↦ h.orbit x b ∈ N)
  · exact hc.preimage (h.orbit x).continuous
  · intro g
    rw [h.orbit_of]
    exact hg g
  · rw [map_zero]
    exact N.zero_mem
  · intro b c hb hc
    rw [map_add]
    exact N.add_mem hb hc
  · intro r b hb
    rw [map_smul]
    exact N.smul_mem _ hb

/-- On discrete modules there is no further continuity requirement. -/
theorem continuous_discrete [DiscreteTopology M] [SMulCommClass G R M]
    [ContinuousConstSMul G M] :
    letI := h.module
    ContinuousSMul (CompletedGroupAlgebraCarrier R G) M := by
  let _ := h.module
  exact ⟨continuous_prod_of_discrete_right.mpr fun x ↦ (h.orbit x).continuous⟩

variable [CompactSpace G] [ContinuousSMul G M] [IsTopologicalAddGroup M]

omit [TopologicalSpace R] [IsTopologicalRing R] [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
/-- The group sends a uniform neighborhood of zero into any given open
coefficient submodule. -/
theorem exists_uniform_neighborhood (N : Submodule R M) (ho : IsOpen (N : Set M)) :
    ∃ V : Set M, IsOpen V ∧ 0 ∈ V ∧ ∀ g : G, ∀ x ∈ V, g • x ∈ N := by
  let W := (fun p : G × M ↦ p.1 • p.2) ⁻¹' (N : Set M)
  have hw : IsOpen W := ho.preimage continuous_smul
  have hs : (Set.univ : Set G) ×ˢ ({0} : Set M) ⊆ W := by
    rintro ⟨g, x⟩ ⟨_, (rfl : x = 0)⟩
    change g • (0 : M) ∈ N
    rw [smul_zero]
    exact N.zero_mem
  obtain ⟨_, V, _, hv, hu, h0, ht⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hw hs
  exact ⟨V, hv, h0 rfl, fun g x hx ↦ ht (a := (g, x)) ⟨hu trivial, hx⟩⟩

/-- On profinite modules the extended scalar action is jointly continuous. -/
theorem continuous_profinite [CompactSpace R] [ContinuousSMul R M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [SMulCommClass G R M] :
    letI := h.module
    ContinuousSMul (CompletedGroupAlgebraCarrier R G) M := by
  let _ := h.module
  refine ⟨continuous_additive_family (fun a : CompletedGroupAlgebraCarrier R G ↦ (a • ·))
    (fun x ↦ (h.orbit x).continuous) smul_sub ?_⟩
  intro U
  obtain ⟨N, ho, hu, _⟩ := profiniteModule_hasFiniteIndexSubmoduleBasis R M _
    (U.isOpen.mem_nhds U.zero_mem)
  obtain ⟨V, hv, h0, ht⟩ := exists_uniform_neighborhood (G := G) N ho
  refine ⟨V, hv, h0, fun a x hx ↦ hu ?_⟩
  exact h.orbit_mem (N := N) (N.toAddSubgroup.isClosed_of_isOpen ho) (fun g ↦ ht g x hx) a

end HasExtendedOrbits

end GroupAction

end CompletedGroupAlgebra
