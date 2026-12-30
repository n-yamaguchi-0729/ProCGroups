/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.CompletionMap
public import Mathlib.Topology.Algebra.GroupCompletion

/-!
# Topology and uniform completion of the algebraic tensor product

Give the abstract tensor the topology induced by its map to the
completed tensor. This topology need not be Hausdorff. The canonical
map has dense range and induces the group uniformity. Thus it realizes
a separated completion (Ribes–Zalesskii, Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable [TopologicalSpace A] [TopologicalSpace B] [ContinuousConstSMul Λᵐᵒᵖ A]
variable [CompactSpace A] [T2Space A] [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- The group topology induced by the map to the completed tensor. -/
@[instance_reducible] def completionTopology : TopologicalSpace (AbstractTensor Λ A B) :=
  TopologicalSpace.induced (completionMap Λ) inferInstance

attribute [local instance] completionTopology

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The induced topology makes the abstract tensor a topological group. -/
theorem topologicalAddGroup : IsTopologicalAddGroup (AbstractTensor Λ A B) :=
  isTopologicalAddGroup_induced (completionMap Λ)

attribute [local instance] topologicalAddGroup

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The canonical homomorphism induces the chosen topology. -/
theorem isInducing_completionMap :
    Topology.IsInducing (completionMap (A := A) (B := B) Λ) := ⟨rfl⟩

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- Continuity of the canonical homomorphism. -/
theorem continuous_completionMap :
    Continuous (completionMap (A := A) (B := B) Λ) :=
  isInducing_completionMap.continuous

attribute [local instance] IsTopologicalAddGroup.rightUniformSpace
  isUniformAddGroup_of_addCommGroup

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The group uniformity is induced by the completion map. -/
theorem isUniformInducing_completionMap :
    IsUniformInducing (completionMap (A := A) (B := B) Λ) :=
  AddMonoidHom.isUniformInducing_of_isInducing isInducing_completionMap

/-- The compact completed tensor is a separated uniform completion
of its algebraic counterpart. -/
def completion : AbstractCompletion (AbstractTensor Λ A B) where
  space := CompletedTensor Λ A B
  coe := completionMap Λ
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := isUniformInducing_completionMap
  dense := completionMap_denseRange

end AbstractTensor

end CompletedGroupAlgebra
