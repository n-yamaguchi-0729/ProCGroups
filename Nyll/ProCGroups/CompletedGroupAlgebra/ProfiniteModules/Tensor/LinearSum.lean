/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SumRight
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SumLeft
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.LinearMap

/-!
# Binary direct sums over a second coefficient ring

The splittings by projections are isomorphisms of topological modules
for any scalar ring acting compatibly on the first factors
(Ribes–Zalesskii, Proposition 5.5.3(b,f)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [IsTopologicalAddGroup A] [CompactSpace A]
variable [T2Space A] [TotallyDisconnectedSpace A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C]
variable [ContinuousConstSMul Λᵐᵒᵖ C] [IsTopologicalAddGroup C] [CompactSpace C]
variable [T2Space C] [TotallyDisconnectedSpace C]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Λ D]
variable [CompactSpace D] [T2Space D]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable [Module Δ C] [SMulCommClass Δ Λᵐᵒᵖ C] [ContinuousConstSMul Δ C]

/-- Linearity of the splitting in the second factor. -/
def linearSumRight : CompletedTensor Λ A (B × D) ≃L[Δ]
    CompletedTensor Λ A B × CompletedTensor Λ A D :=
  ⟨sumRight.toAddEquiv.toLinearEquiv
      (fun r x ↦ Prod.ext (map_smul (mapRight A Δ (ContinuousLinearMap.fst Λ B D)) r x)
        (map_smul (mapRight A Δ (ContinuousLinearMap.snd Λ B D)) r x)),
    sumRight.continuous, sumRight.symm.continuous⟩

variable (Δ) in
/-- The linear splitting in the second factor distributes a pure tensor
over both coordinates. -/
theorem linearSumRight_tmul (a : A) (b : B) (d : D) :
    linearSumRight (Δ := Δ) (tmul Λ a (b, d)) = (tmul Λ a b, tmul Λ a d) :=
  sumRight_tmul a b d

/-- Linearity of the splitting in the first factor. -/
def linearSumLeft : CompletedTensor Λ (A × C) B ≃L[Δ]
    CompletedTensor Λ A B × CompletedTensor Λ C B := by
  let e := ContinuousLinearMap.id Λ B
  let f := mapLinear (ContinuousLinearMap.fst Λᵐᵒᵖ A C) e (fun (_ : Δ) _ ↦ rfl)
  let g := mapLinear (ContinuousLinearMap.snd Λᵐᵒᵖ A C) e (fun (_ : Δ) _ ↦ rfl)
  exact ⟨sumLeft.toAddEquiv.toLinearEquiv
      (fun r x ↦ Prod.ext (map_smul f r x) (map_smul g r x)),
    sumLeft.continuous, sumLeft.symm.continuous⟩

variable (Δ) in
/-- The linear splitting in the first factor distributes a pure tensor
over both coordinates. -/
theorem linearSumLeft_tmul (a : A) (c : C) (b : B) :
    linearSumLeft (Δ := Δ) (tmul Λ (a, c) b) = (tmul Λ a b, tmul Λ c b) :=
  sumLeft_tmul a c b

end CompletedTensor

end CompletedGroupAlgebra
