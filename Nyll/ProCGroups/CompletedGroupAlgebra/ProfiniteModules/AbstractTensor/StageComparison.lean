/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.StageSystem
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TensorComparison

/-!
# Comparing the two tensor systems at finite stages

The canonical identifications of algebraic with completed tensor
products of finite modules give an isomorphism of inverse limits
(Ribes–Zalesskii, Lemma 5.5.1).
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
variable [∀ i, Finite (S.X i)] [∀ j, Finite (T.X j)]

/-- The comparison isomorphism at one pair of finite stages. -/
def stageEquiv (i : I × J) : (algebraicSystem Λ S T).X i ≃ₜ+ (system Λ S T).X i :=
  AbstractTensor.finiteEquiv

/-- Stage comparisons commute with the tensor products of transitions. -/
theorem stageEquiv_transition {i j : I × J} (h : i ≤ j)
    (x : (algebraicSystem Λ S T).X j) :
    stageEquiv Λ S T i ((algebraicSystem Λ S T).map h x) =
      (system Λ S T).map h (stageEquiv Λ S T j x) :=
  AbstractTensor.completionMap_natural
    (transitionLinear Λᵐᵒᵖ S h.1) (transitionLinear Λ T h.2) x

/-- Inverse stage comparisons also commute with transitions. -/
theorem stageEquiv_symm_transition (x : (system Λ S T).inverseLimit) (i j : I × J) (h : i ≤ j) :
    (algebraicSystem Λ S T).map h ((stageEquiv Λ S T j).symm (x.val j)) =
      (stageEquiv Λ S T i).symm (x.val i) := by
  apply (stageEquiv Λ S T i).injective
  rw [stageEquiv_transition, ContinuousAddEquiv.apply_symm_apply,
    ContinuousAddEquiv.apply_symm_apply]
  exact x.property i j h

/-- The two systems have canonically isomorphic limits. -/
def stageLimitEquiv :
    (algebraicSystem Λ S T).inverseLimit ≃ₜ+ (system Λ S T).inverseLimit where
  toFun x := ⟨fun i ↦ stageEquiv Λ S T i (x.val i), fun i j h ↦
    (stageEquiv_transition Λ S T h (x.val j)).symm.trans
      (congrArg (stageEquiv Λ S T i) (x.property i j h))⟩
  invFun x := ⟨fun i ↦ (stageEquiv Λ S T i).symm (x.val i),
    stageEquiv_symm_transition Λ S T x⟩
  left_inv x := Subtype.ext (funext fun i ↦ (stageEquiv Λ S T i).symm_apply_apply (x.val i))
  right_inv x := Subtype.ext (funext fun i ↦ (stageEquiv Λ S T i).apply_symm_apply (x.val i))
  map_add' x y := Subtype.ext (funext fun i ↦ map_add (stageEquiv Λ S T i) (x.val i) (y.val i))
  continuous_toFun := (continuous_pi fun i ↦ (stageEquiv Λ S T i).continuous.comp
    ((algebraicSystem Λ S T).continuous_projection i)).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦ (stageEquiv Λ S T i).symm.continuous.comp
    ((system Λ S T).continuous_projection i)).subtype_mk _

/-- Naturality for projection to an algebraic tensor of finite modules. -/
theorem stageEquiv_project (i : I × J) (t : AbstractTensor Λ S.inverseLimit T.inverseLimit) :
    stageEquiv Λ S T i (algebraicProject Λ S T i t) =
      project Λ S T i (AbstractTensor.completionMap Λ t) :=
  AbstractTensor.completionMap_natural
    (projectionLinear Λᵐᵒᵖ S i.1) (projectionLinear Λ T i.2) t

end TensorLimit

end CompletedGroupAlgebra
