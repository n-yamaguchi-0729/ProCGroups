/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.FiniteStageLimit
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LimitLinearity

/-!
# Finite-stage tensor presentation over a coefficient ring

When the system of right modules carries a compatible left action,
the presentation by ordinary tensors of the finite stages is an
isomorphism of topological coefficient modules (Ribes–Zalesskii,
Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom

attribute [local instance] instAddCommGroupAddInverseLimit
  AbstractTensor.discreteSpace AbstractTensor.discreteTopology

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

variable [∀ i, Finite (S.X i)] [∀ j, Finite (T.X j)]

instance : IsModuleSystem Δ (algebraicSystem Λ S T) where
  map_smul {i j} h r x := by
    apply (stageEquiv Λ S T i).injective
    have he (k : I × J) (y : (algebraicSystem Λ S T).X k) :
        stageEquiv Λ S T k (r • y) = r • stageEquiv Λ S T k y :=
      AbstractTensor.completionMap_smul r y
    rw [stageEquiv_transition, he, IsModuleSystem.map_smul, he, stageEquiv_transition]

/-- The stagewise identification of the two systems is linear over
the additional ring. -/
theorem stageLimitEquiv_smul (r : Δ) (x : (algebraicSystem Λ S T).inverseLimit) :
    stageLimitEquiv Λ S T (r • x) = r • stageLimitEquiv Λ S T x :=
  Subtype.ext (funext fun i ↦ AbstractTensor.completionMap_smul r (x.val i))

variable [CompactSpace Λ] [∀ i, IsTopologicalAddGroup (T.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]

/-- The completed tensor of limits as the limit of the ordinary
tensors, with the coefficient-module structures. -/
def algebraicLimitLinearEquiv :
    CompletedTensor Λ S.inverseLimit T.inverseLimit ≃L[Δ] (algebraicSystem Λ S T).inverseLimit :=
  let e := stageLimitEquiv Λ S T
  let v : (algebraicSystem Λ S T).inverseLimit ≃L[Δ] (system Λ S T).inverseLimit :=
    ⟨e.toAddEquiv.toLinearEquiv (stageLimitEquiv_smul Λ S T Δ),
      e.continuous, e.symm.continuous⟩
  (linearEquiv Λ S T Δ).trans v.symm

/-- The linear presentation has the prescribed coordinates. -/
theorem algebraicLimitLinearEquiv_tmul (a : S.inverseLimit) (b : T.inverseLimit) (i : I × J) :
    (algebraicLimitLinearEquiv Λ S T Δ (CompletedTensor.tmul Λ a b)).val i =
      AbstractTensor.tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  algebraicLimitEquiv_tmul Λ S T a b i

end TensorLimit

end CompletedGroupAlgebra
