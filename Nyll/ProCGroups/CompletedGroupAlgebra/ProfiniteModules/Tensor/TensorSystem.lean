/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseSystem

/-!
# Inverse systems of completed tensor products

For two systems of modules take the tensor products at pairs of
indices and the tensor products of the transition maps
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

/-- The map on stage tensors induced by a pair of transitions. -/
def transition {i j : I × J} (h : i ≤ j) :
    CompletedTensor Λ (S.X j.1) (T.X j.2) →ₜ+ CompletedTensor Λ (S.X i.1) (T.X i.2) :=
  CompletedTensor.map (transitionLinear Λᵐᵒᵖ S h.1) (transitionLinear Λ T h.2)

/-- Transition maps operate separately on the two factors. -/
theorem transition_tmul {i j : I × J} (h : i ≤ j) (a : S.X j.1) (b : T.X j.2) :
    transition Λ S T h (tmul Λ a b) = tmul Λ (S.map h.1 a) (T.map h.2 b) :=
  map_tmul (transitionLinear Λᵐᵒᵖ S h.1) (transitionLinear Λ T h.2) a b

/-- Transition along a reflexive comparison is the identity. -/
theorem transition_id (i : I × J) :
    transition Λ S T (le_refl i) = ContinuousAddMonoidHom.id _ := by
  apply addHom_ext
  intro a b
  rw [transition_tmul, S.map_id_apply, T.map_id_apply]
  rfl

/-- The transition maps compose. -/
theorem transition_comp {i j k : I × J} (h : i ≤ j) (h' : j ≤ k) :
    (transition Λ S T h).comp (transition Λ S T h') = transition Λ S T (h.trans h') := by
  apply addHom_ext
  intro a b
  change transition Λ S T h (transition Λ S T h' (tmul Λ a b)) = _
  rw [transition_tmul, transition_tmul, transition_tmul, S.map_comp_apply, T.map_comp_apply]

/-- The inverse system of completed tensor products at pairs of indices. -/
abbrev system : InverseSystem (I := I × J) where
  X i := CompletedTensor Λ (S.X i.1) (T.X i.2)
  topologicalSpace _ := inferInstance
  map h := transition Λ S T h
  continuous_map h := (transition Λ S T h).continuous
  map_id i := funext fun t ↦ DFunLike.congr_fun (transition_id Λ S T i) t
  map_comp h h' := funext fun t ↦ DFunLike.congr_fun (transition_comp Λ S T h h') t

instance : IsAddGroupSystem (system Λ S T) where
  map_zero h := map_zero (transition Λ S T h)
  map_add h := map_add (transition Λ S T h)
  map_neg h := map_neg (transition Λ S T h)

end TensorLimit

end CompletedGroupAlgebra
