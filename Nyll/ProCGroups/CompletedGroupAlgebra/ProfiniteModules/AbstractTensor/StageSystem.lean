/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.FiniteComparison
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TensorSystem

/-!
# The inverse system of ordinary tensor products

Equip each algebraic tensor product at a pair of indices with the
discrete topology. The construction applies in particular to the
finite stages used in Ribes–Zalesskii, Lemma 5.5.1.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom

attribute [local instance] instAddCommGroupAddInverseLimit
  AbstractTensor.discreteSpace AbstractTensor.discreteTopology

variable (Λ : Type*) [Ring Λ]
variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module Λᵐᵒᵖ (S.X i)] [IsModuleSystem Λᵐᵒᵖ S]
variable {J : Type*} [Preorder J] (T : InverseSystem (I := J))
  [∀ i, AddCommGroup (T.X i)] [IsAddGroupSystem T]
  [∀ i, Module Λ (T.X i)] [IsModuleSystem Λ T]

/-- The ordinary tensor product of two linear transitions. -/
def algebraicTransition {i j : I × J} (h : i ≤ j) :
    AbstractTensor Λ (S.X j.1) (T.X j.2) →+ AbstractTensor Λ (S.X i.1) (T.X i.2) :=
  AbstractTensor.map (transitionLinear Λᵐᵒᵖ S h.1).toLinearMap
    (transitionLinear Λ T h.2).toLinearMap

/-- Identity on algebraic stage tensors. -/
theorem algebraicTransition_id (i : I × J) :
    algebraicTransition Λ S T (le_refl i) = AddMonoidHom.id _ := by
  apply AbstractTensor.ext
  intro a b
  change AbstractTensor.tmul Λ (S.map (le_refl i.1) a) (T.map (le_refl i.2) b) =
    AbstractTensor.tmul Λ a b
  rw [S.map_id_apply, T.map_id_apply]

/-- The algebraic stage transitions compose. -/
theorem algebraicTransition_comp {i j k : I × J} (h : i ≤ j) (h' : j ≤ k) :
    (algebraicTransition Λ S T h).comp (algebraicTransition Λ S T h') =
      algebraicTransition Λ S T (h.trans h') := by
  apply AbstractTensor.ext
  intro a b
  change AbstractTensor.tmul Λ (S.map h.1 (S.map h'.1 a)) (T.map h.2 (T.map h'.2 b)) = _
  rw [S.map_comp_apply, T.map_comp_apply]
  rfl

/-- The inverse system of ordinary tensor products of the stages. -/
abbrev algebraicSystem : InverseSystem (I := I × J) where
  X i := AbstractTensor Λ (S.X i.1) (T.X i.2)
  topologicalSpace _ := inferInstance
  map h := algebraicTransition Λ S T h
  continuous_map _ := continuous_of_discreteTopology
  map_id i := funext fun t ↦ DFunLike.congr_fun (algebraicTransition_id Λ S T i) t
  map_comp h h' := funext fun t ↦ DFunLike.congr_fun (algebraicTransition_comp Λ S T h h') t

instance : IsAddGroupSystem (algebraicSystem Λ S T) where
  map_zero h := map_zero (algebraicTransition Λ S T h)
  map_add h := map_add (algebraicTransition Λ S T h)
  map_neg h := map_neg (algebraicTransition Λ S T h)

/-- The homomorphism into an ordinary tensor product of two stages. -/
def algebraicProject (i : I × J) :
    AbstractTensor Λ S.inverseLimit T.inverseLimit →+ (algebraicSystem Λ S T).X i :=
  AbstractTensor.map (projectionLinear Λᵐᵒᵖ S i.1).toLinearMap
    (projectionLinear Λ T i.2).toLinearMap

end TensorLimit

end CompletedGroupAlgebra
