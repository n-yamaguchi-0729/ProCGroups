/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.InducedTopology

/-!
# Comparison with the canonical separated completion

The completed tensor product agrees, as a topological abelian group,
with the uniform completion of the abstract tensor product in its
induced topology. The comparison extends the original map on algebraic
tensors (Ribes–Zalesskii, Lemma 5.5.1).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

open UniformSpace

attribute [local instance] completionTopology topologicalAddGroup
attribute [local instance] IsTopologicalAddGroup.rightUniformSpace
  isUniformAddGroup_of_addCommGroup

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable [TopologicalSpace A] [TopologicalSpace B] [ContinuousConstSMul Λᵐᵒᵖ A]
variable [CompactSpace A] [T2Space A] [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- The canonical uniform isomorphism from the separated completion
to the completed tensor. -/
def uniformEquiv : Completion (AbstractTensor Λ A B) ≃ᵤ CompletedTensor Λ A B :=
  Completion.cPkg.compareEquiv completion

/-- The uniform isomorphism restricts to the original map of tensors. -/
theorem uniformEquiv_coe (t : AbstractTensor Λ A B) :
    uniformEquiv (↑t : Completion (AbstractTensor Λ A B)) = completionMap Λ t :=
  Completion.cPkg.compare_coe completion t

/-- The uniform isomorphism preserves addition, by density of
algebraic tensors. -/
theorem uniformEquiv_add (s t : Completion (AbstractTensor Λ A B)) :
    uniformEquiv (s + t) = uniformEquiv s + uniformEquiv t := by
  let e := uniformEquiv (Λ := Λ) (A := A) (B := B)
  refine Completion.induction_on₂ (p := fun x y ↦ e (x + y) = e x + e y) s t ?_ ?_
  · exact isClosed_eq (e.continuous.comp continuous_add)
      ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
  · intro x y
    unfold e
    rw [← Completion.coe_add, uniformEquiv_coe, uniformEquiv_coe, uniformEquiv_coe, map_add]

/-- The completed tensor product is canonically the separated additive
completion of the ordinary tensor product. -/
def completionEquiv : Completion (AbstractTensor Λ A B) ≃ₜ+ CompletedTensor Λ A B where
  toEquiv := uniformEquiv.toEquiv
  map_add' := uniformEquiv_add
  continuous_toFun := uniformEquiv.continuous
  continuous_invFun := uniformEquiv.symm.continuous

/-- On a pure tensor the comparison gives the corresponding completed
pure tensor. -/
theorem completionEquiv_tmul (a : A) (b : B) :
    completionEquiv (↑(tmul Λ a b) : Completion (AbstractTensor Λ A B)) =
      CompletedTensor.tmul Λ a b :=
  uniformEquiv_coe (tmul Λ a b)

end AbstractTensor

end CompletedGroupAlgebra
