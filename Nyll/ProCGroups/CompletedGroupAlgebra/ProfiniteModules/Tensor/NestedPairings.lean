/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DualOfBimoduleTensor
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DiscreteAdjunction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomFinitePresentation

/-!
# Balanced pairings on nested completed tensor products

Apply the tensor-Hom adjunction with the discrete character module
as target. The resulting equivalence of balanced pairings expresses
associativity before dualization (Ribes–Zalesskii, Proposition 5.5.4(d)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule SecondAction.module SecondAction.continuousConstSMul

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ] [TopologicalSpace Δ] [CompactSpace Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable [ContinuousConstSMul Λᵐᵒᵖ A] [CompactSpace A] [T2Space A]
variable {D : Type*} [AddCommGroup D] [TopologicalSpace D] [Module Δᵐᵒᵖ D]
variable [ContinuousSMul Δᵐᵒᵖ D] [IsTopologicalAddGroup D] [CompactSpace D]
variable [T2Space D] [TotallyDisconnectedSpace D]
variable [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A] [ContinuousConstSMul Δ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [CompactSpace B] [T2Space B]

local instance : SMulCommClass Λᵐᵒᵖ Δ A := SMulCommClass.symm _ _ _

/-- Reassociate a balanced pairing on two successive tensor products. -/
def assocPairing :
    BalancedDual Λ (CompletedTensor Δ D A) B ≃ₜ+
      BalancedDual Δ D (CompletedTensor Λ A B) :=
  (postcompEquiv B (homDualEquiv (Δ := Δ) (Λ := Λ) (D := D) (A := A))).symm.trans
    tensorHomEquiv

/-- The pairing equivalence preserves values on three pure factors. -/
theorem assocPairing_eval (g : BalancedDual Λ (CompletedTensor Δ D A) B)
    (d : D) (a : A) (b : B) :
    (assocPairing g).eval d (tmul Λ a b) = g.eval (tmul Δ d a) b := by
  let e := homDualEquiv (Δ := Δ) (Λ := Λ) (D := D) (A := A)
  let f := (postcompEquiv B e).symm (ofMap g.toMap)
  change (tensorHomEquiv f (tmul Λ a b)).eval d = _
  rw [tensorHomEquiv_tmul]
  exact congrArg (fun χ : OppositeDual (CompletedTensor Δ D A) ↦ χ.eval (tmul Δ d a))
    (e.apply_symm_apply (g.toMap b))

end CompletedTensor

end CompletedGroupAlgebra
