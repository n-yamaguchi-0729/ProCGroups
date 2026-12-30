/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LimitEquivalence
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearMap

/-!
# Scalar compatibility of inverse limits of tensor products

The tensor of limits is canonically isomorphic to the limit of tensors
over any further coefficient ring acting from the left on the system
of right modules. This includes the scalar ring of a profinite algebra
(Ribes–Zalesskii, Lemma 5.5.2).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom CompletedTensor

attribute [local instance] instAddCommGroupAddInverseLimit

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
variable (Δ : Type*) [Ring Δ] [TopologicalSpace Δ]
variable [∀ i, Module Δ (S.X i)] [IsModuleSystem Δ S] [∀ i, ContinuousSMul Δ (S.X i)]
  [∀ i, SMulCommClass Δ Λᵐᵒᵖ (S.X i)]

local instance : SMulCommClass Δ Λᵐᵒᵖ S.inverseLimit where
  smul_comm r s x := Subtype.ext (funext fun i ↦ smul_comm r s (S.projection i x))

instance : IsModuleSystem Δ (system Λ S T) where
  map_smul h r x := map_smul
    (mapLinear (transitionLinear Λᵐᵒᵖ S h.1) (transitionLinear Λ T h.2)
      (fun (d : Δ) a ↦ IsModuleSystem.map_smul (S := S) h.1 d a)) r x

/-- Tensoring projections commutes with every extra scalar. -/
theorem project_smul (i : I × J) (d : Δ) (t : CompletedTensor Λ S.inverseLimit T.inverseLimit) :
    project Λ S T i (d • t) = d • project Λ S T i t :=
  map_smul (mapLinear (projectionLinear Λᵐᵒᵖ S i.1) (projectionLinear Λ T i.2)
    (fun (_ : Δ) _ ↦ rfl)) d t

/-- The canonical comparison is linear over the additional scalars. -/
theorem comparison_smul (d : Δ) (t : CompletedTensor Λ S.inverseLimit T.inverseLimit) :
    comparison Λ S T (d • t) = d • comparison Λ S T t :=
  Subtype.ext (funext fun i ↦ project_smul Λ S T Δ i d t)

variable [CompactSpace Λ] [∀ i, IsTopologicalAddGroup (T.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]

/-- The topological module equivalence between the tensor of limits and
the limit of tensors. -/
def linearEquiv :
    CompletedTensor Λ S.inverseLimit T.inverseLimit ≃L[Δ] (system Λ S T).inverseLimit :=
  let e := equiv Λ S T
  ⟨e.toAddEquiv.toLinearEquiv (comparison_smul Λ S T Δ), e.continuous, e.symm.continuous⟩

/-- Evaluation of the coefficient-linear comparison on pure tensors. -/
theorem linearEquiv_tmul (a : S.inverseLimit) (b : T.inverseLimit) (i : I × J) :
    (linearEquiv Λ S T Δ (tmul Λ a b)).val i =
      tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  comparison_tmul Λ S T a b i

end TensorLimit

end CompletedGroupAlgebra
