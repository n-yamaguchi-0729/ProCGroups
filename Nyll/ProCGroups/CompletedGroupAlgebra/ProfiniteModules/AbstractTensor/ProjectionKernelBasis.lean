/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.CofinalityAndDensity

/-!
# Kernel bases from discrete inverse systems

For a homomorphism inducing the topology from an inverse limit of
discrete abelian groups, the kernels of its components form a
neighborhood basis at zero.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

open scoped Topology

variable {I : Type*} [Preorder I] [Nonempty I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, DiscreteTopology (S.X i)]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]

/-- The projections of a topologically inducing homomorphism to a
discrete inverse system provide a basis via their kernels. -/
theorem hasBasis_projection_ker (hd : Directed (· ≤ ·) (id : I → I))
    (f : M →+ S.inverseLimit) (hf : Topology.IsInducing f) :
    (𝓝 (0 : M)).HasBasis (fun _ : I ↦ True)
      (fun i ↦ (((projectionAddHom S i).comp f).ker : Set M)) := by
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    rw [hf.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
    obtain ⟨V, hv, hs⟩ := hU
    obtain ⟨W, hW, ho, hz⟩ := mem_nhds_iff.mp hv
    obtain ⟨i, D, _, hD, hsub⟩ := S.exists_projection_preimage_subset hd ho hz
    refine ⟨i, trivial, fun x hx ↦ hs (hW (hsub ?_))⟩
    have he : S.projection i (f x) = 0 := hx
    change S.projection i (f x) ∈ D
    rw [he]
    exact hD
  · rintro ⟨i, _, hi⟩
    apply Filter.mem_of_superset _ hi
    have hc := (S.continuous_projection i).comp hf.continuous
    have ho := (isOpen_discrete ({0} : Set (S.X i))).preimage hc
    exact ho.mem_nhds (show S.projection i (f 0) = 0 by rw [map_zero]; rfl)

end TensorLimit

end CompletedGroupAlgebra
