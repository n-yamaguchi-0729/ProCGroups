/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TensorSystem

/-!
# Comparing a tensor product of limits to the limit of tensor products

The projections of the two systems induce a continuous comparison
map with the expected effect on generators (Ribes–Zalesskii,
Lemma 5.5.2).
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

/-- The tensor product of two projection maps. -/
def project (i : I × J) :
    CompletedTensor Λ S.inverseLimit T.inverseLimit →ₜ+ CompletedTensor Λ (S.X i.1) (T.X i.2) :=
  CompletedTensor.map (projectionLinear Λᵐᵒᵖ S i.1) (projectionLinear Λ T i.2)

/-- Projection of a pure tensor. -/
theorem project_tmul (i : I × J) (a : S.inverseLimit) (b : T.inverseLimit) :
    project Λ S T i (tmul Λ a b) = tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  map_tmul (projectionLinear Λᵐᵒᵖ S i.1) (projectionLinear Λ T i.2) a b

/-- The projected tensors are compatible with transition maps. -/
theorem transition_project {i j : I × J} (h : i ≤ j) :
    (transition Λ S T h).comp (project Λ S T j) = project Λ S T i := by
  apply addHom_ext
  intro a b
  change transition Λ S T h (project Λ S T j (tmul Λ a b)) = _
  rw [project_tmul, project_tmul, transition_tmul, S.projection_compatible,
    T.projection_compatible]

/-- The comparison map from the completed tensor of inverse limits. -/
def comparison :
    CompletedTensor Λ S.inverseLimit T.inverseLimit →ₜ+ (system Λ S T).inverseLimit where
  toFun t := ⟨fun i ↦ project Λ S T i t, fun _ _ h ↦
    DFunLike.congr_fun (transition_project Λ S T h) t⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (project Λ S T i))
  map_add' s t := Subtype.ext (funext fun i ↦ map_add (project Λ S T i) s t)
  continuous_toFun := (continuous_pi fun i ↦ (project Λ S T i).continuous).subtype_mk _

/-- The components are the original tensor projections. -/
theorem comparison_apply (t : CompletedTensor Λ S.inverseLimit T.inverseLimit) (i : I × J) :
    (comparison Λ S T t).val i = project Λ S T i t := rfl

/-- The comparison map sends a pure tensor to the family of pure
tensors of the coordinates. -/
theorem comparison_tmul (a : S.inverseLimit) (b : T.inverseLimit) (i : I × J) :
    (comparison Λ S T (tmul Λ a b)).val i =
      tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  project_tmul Λ S T i a b

end TensorLimit

end CompletedGroupAlgebra
