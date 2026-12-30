/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.StageComparison
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LimitEquivalence

/-!
# Finite-stage presentation of the completed tensor product

For two inverse systems of finite modules over a compact ring the
ordinary tensor products of the finite stages have limit the completed
tensor product, canonically (Ribes–Zalesskii, Lemma 5.5.1).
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
variable [CompactSpace Λ] [∀ i, IsTopologicalAddGroup (T.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]
variable [∀ i, Finite (S.X i)] [∀ j, Finite (T.X j)]

/-- The inverse limit of the algebraic tensors of the finite stages
is the completed tensor of the limits. -/
def algebraicLimitEquiv :
    CompletedTensor Λ S.inverseLimit T.inverseLimit ≃ₜ+ (algebraicSystem Λ S T).inverseLimit :=
  (equiv Λ S T).trans (stageLimitEquiv Λ S T).symm

/-- The isomorphism sends the completion of an algebraic tensor to the
tuple of its finite projections. -/
theorem algebraicLimitEquiv_completionMap
    (t : AbstractTensor Λ S.inverseLimit T.inverseLimit) (i : I × J) :
    (algebraicLimitEquiv Λ S T (AbstractTensor.completionMap Λ t)).val i =
      algebraicProject Λ S T i t := by
  change (stageEquiv Λ S T i).symm (project Λ S T i (AbstractTensor.completionMap Λ t)) = _
  rw [← stageEquiv_project, ContinuousAddEquiv.symm_apply_apply]

/-- Completed pure tensors go to ordinary pure tensors stagewise. -/
theorem algebraicLimitEquiv_tmul (a : S.inverseLimit) (b : T.inverseLimit) (i : I × J) :
    (algebraicLimitEquiv Λ S T (CompletedTensor.tmul Λ a b)).val i =
      AbstractTensor.tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  algebraicLimitEquiv_completionMap Λ S T (AbstractTensor.tmul Λ a b) i

/-- A compatible family of ordinary tensors is the projection of a
unique completed tensor. -/
theorem existsUnique_lift_family (x : (algebraicSystem Λ S T).inverseLimit) :
    ∃! t : CompletedTensor Λ S.inverseLimit T.inverseLimit,
      ∀ i, project Λ S T i t = stageEquiv Λ S T i (x.val i) := by
  let e := algebraicLimitEquiv Λ S T
  refine ⟨e.symm x, ?_, ?_⟩
  · intro i
    exact project_equiv_symm Λ S T (stageLimitEquiv Λ S T x) i
  · intro t ht
    apply (equiv Λ S T).injective
    change equiv Λ S T t = equiv Λ S T ((equiv Λ S T).symm (stageLimitEquiv Λ S T x))
    rw [ContinuousAddEquiv.apply_symm_apply]
    exact Subtype.ext (funext ht)

end TensorLimit

end CompletedGroupAlgebra
