/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.CompletionMap

/-!
# Naturality of tensor completion

The natural map into the completed tensor product commutes with maps
induced by continuous linear homomorphisms in both variables.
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
variable {C : Type*} [AddCommGroup C] [Module Λᵐᵒᵖ C]
variable {D : Type*} [AddCommGroup D] [Module Λ D]
variable [TopologicalSpace C] [TopologicalSpace D] [ContinuousConstSMul Λᵐᵒᵖ C]
variable [CompactSpace C] [T2Space C] [IsTopologicalAddGroup C] [TotallyDisconnectedSpace C]
variable [CompactSpace D] [T2Space D]

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The square formed by the two tensor products and their comparison
maps is commutative. -/
theorem completionMap_natural (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)
    (t : AbstractTensor Λ A B) :
    completionMap Λ (map f.toLinearMap g.toLinearMap t) =
      CompletedTensor.map f g (completionMap Λ t) := by
  induction t using inductionOn with
  | pure a b => exact (CompletedTensor.map_tmul f g a b).symm
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

end AbstractTensor

end CompletedGroupAlgebra
