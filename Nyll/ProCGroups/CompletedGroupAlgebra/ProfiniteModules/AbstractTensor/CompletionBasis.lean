/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.SeparatedCompletion
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.FiniteStageLimit
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.ProjectionKernelBasis

/-!
# The topology given by the finite tensor projections

The kernels of the natural maps from the algebraic tensor product
to the finite stages form a basis at zero in the topology whose
separated completion is the completed tensor product (Ribes–Zalesskii,
Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

open scoped Topology

attribute [local instance] AbstractTensor.discreteSpace

variable (Λ : Type*) [Ring Λ] [TopologicalSpace Λ]
variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module Λᵐᵒᵖ (S.X i)] [IsModuleSystem Λᵐᵒᵖ S]
  [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, CompactSpace (S.X i)]
  [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, ContinuousSMul Λᵐᵒᵖ (S.X i)]
variable {J : Type*} [Preorder J] (T : InverseSystem (I := J))
  [∀ i, AddCommGroup (T.X i)] [IsAddGroupSystem T]
  [∀ i, Module Λ (T.X i)] [IsModuleSystem Λ T]
  [∀ i, CompactSpace (T.X i)] [∀ i, T2Space (T.X i)]
variable [CompactSpace Λ] [∀ i, IsTopologicalAddGroup (T.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]
variable [∀ i, Finite (S.X i)] [∀ j, Finite (T.X j)]

local instance : TopologicalSpace (AbstractTensor Λ S.inverseLimit T.inverseLimit) :=
  AbstractTensor.completionTopology

/-- The canonical homomorphism from the algebraic tensor of limits to
the limit of algebraic tensors. -/
def diagonal : AbstractTensor Λ S.inverseLimit T.inverseLimit →+
    (algebraicSystem Λ S T).inverseLimit :=
  (algebraicLimitEquiv Λ S T).toAddEquiv.toAddMonoidHom.comp (AbstractTensor.completionMap Λ)

/-- The components are precisely the tensor products of projections. -/
theorem diagonal_component (i : I × J) :
    (projectionAddHom (algebraicSystem Λ S T) i).comp (diagonal Λ S T) =
      algebraicProject Λ S T i :=
  AddMonoidHom.ext fun t ↦ algebraicLimitEquiv_completionMap Λ S T t i

/-- The topology on the algebraic tensor comes from its coordinates. -/
theorem isInducing_diagonal : Topology.IsInducing (diagonal Λ S T) :=
  (algebraicLimitEquiv Λ S T).toHomeomorph.isInducing.comp
    AbstractTensor.isInducing_completionMap

/-- The kernels of the maps to finite-stage tensors form a neighborhood
basis at zero. -/
theorem hasBasis_ker_algebraicProject :
    (𝓝 (0 : AbstractTensor Λ S.inverseLimit T.inverseLimit)).HasBasis (fun _ : I × J ↦ True)
      (fun i ↦ ((algebraicProject Λ S T i).ker :
        Set (AbstractTensor Λ S.inverseLimit T.inverseLimit))) := by
  have hd : Directed (· ≤ ·) (id : I × J → I × J) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i.1 j.1
    obtain ⟨l, hil, hjl⟩ := exists_ge_ge i.2 j.2
    exact ⟨(k, l), ⟨hik, hil⟩, ⟨hjk, hjl⟩⟩
  have : ∀ i, DiscreteTopology ((algebraicSystem Λ S T).X i) :=
    fun _ ↦ AbstractTensor.discreteTopology
  have hb := hasBasis_projection_ker (algebraicSystem Λ S T) hd (diagonal Λ S T)
    (isInducing_diagonal Λ S T)
  have he :
      (fun i ↦ (((projectionAddHom (algebraicSystem Λ S T) i).comp
        (diagonal Λ S T)).ker : Set (AbstractTensor Λ S.inverseLimit T.inverseLimit))) =
      (fun i ↦ ((algebraicProject Λ S T i).ker :
        Set (AbstractTensor Λ S.inverseLimit T.inverseLimit))) :=
    funext fun i ↦ by rw [diagonal_component]
  rw [← he]
  exact hb

end TensorLimit

end CompletedGroupAlgebra
