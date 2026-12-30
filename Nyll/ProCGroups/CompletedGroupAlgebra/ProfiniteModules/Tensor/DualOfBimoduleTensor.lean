/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.SecondAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.HomSourceAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Duality

/-!
# Characters of a completed tensor with a bimodule

The duality with the continuous Hom group is linear for the action
coming from the second factor. This is a step toward associativity
(Ribes–Zalesskii, Proposition 5.5.4(d)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule SecondAction.module SecondAction.continuousConstSMul

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [CompactSpace A] [T2Space A]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Δᵐᵒᵖ D]
variable [ContinuousConstSMul Δᵐᵒᵖ D] [IsTopologicalAddGroup D] [CompactSpace D]
variable [T2Space D] [TotallyDisconnectedSpace D]
variable [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]

local instance : SMulCommClass Λᵐᵒᵖ Δ A := SMulCommClass.symm _ _ _

omit [T2Space D] [TotallyDisconnectedSpace D] in
/-- Evaluate the character on a tensor multiplied through the second
factor. -/
theorem second_smul_eval (r : Λᵐᵒᵖ) (t : CompletedTensor Δ D A)
    (g : BalancedDual Δ D A) :
    (r • t).eval g = t.eval (SecondAction.pull r g) := rfl

/-- The linear identification of the character group with the Hom
module on the bimodule. -/
def homDualEquiv :
    CompactOpenHom Δ A (OppositeDual D) ≃L[Λ] OppositeDual (CompletedTensor Δ D A) := by
  let e : CompactOpenHom Δ A (OppositeDual D) ≃ₜ+ OppositeDual (CompletedTensor Δ D A) :=
    dualEquiv (Λ := Δ) (A := D) (B := A)
  have he : ∀ (r : Λ) f, e (r • f) = r • e f := fun _ _ ↦ OppositeDual.ext fun _ ↦ rfl
  exact ⟨e.toAddEquiv.toLinearEquiv he, e.continuous, e.symm.continuous⟩

/-- The identification is evaluation on pure tensors. -/
theorem homDualEquiv_tmul (f : CompactOpenHom Δ A (OppositeDual D)) (d : D) (a : A) :
    (homDualEquiv (Λ := Λ) f).eval (tmul Δ d a) = (f a).eval d := rfl

end CompletedTensor

end CompletedGroupAlgebra
