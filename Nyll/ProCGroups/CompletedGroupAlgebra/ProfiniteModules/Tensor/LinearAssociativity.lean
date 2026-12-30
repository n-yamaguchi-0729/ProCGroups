/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Associativity

/-!
# Scalar compatibility of associativity

The associator commutes with any left action on the outer right
module by module endomorphisms. In particular it is a topological
isomorphism over the central coefficients (Ribes–Zalesskii,
Proposition 5.5.4(d)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule SecondAction.module SecondAction.continuousConstSMul
  SMulCommClass.symm

section

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [LocallyCompactSpace A] [LocallyCompactSpace B]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable {R : Type*} [Ring R] [Module R B] [SMulCommClass R Λ B] [ContinuousConstSMul R B]

/-- Coefficients on distinct factors commute on the tensor product. -/
theorem factorActions_commute : SMulCommClass Δ R (CompletedTensor Λ A B) where
  smul_comm _ _ _ := CompletedTensor.ext fun _ ↦ rfl

end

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

variable {R : Type*} [Ring R] [Module R D] [SMulCommClass R Δᵐᵒᵖ D] [ContinuousConstSMul R D]

attribute [local instance] factorActions_commute

/-- Associativity respects the scalars acting from the left. -/
theorem assoc_smul (r : R) (t : CompletedTensor Δ D (CompletedTensor Λ A B)) :
    assoc (r • t) = r • assoc t := by
  let u : CompletedTensor Δ D (CompletedTensor Λ A B) →ₜ+
      CompletedTensor Λ (CompletedTensor Δ D A) B :=
    ⟨assoc.toAddEquiv.toAddMonoidHom, assoc.continuous⟩
  let f := u.comp
    ⟨DistribSMul.toAddMonoidHom (CompletedTensor Δ D (CompletedTensor Λ A B)) r,
      continuous_const_smul r⟩
  let g := (show CompletedTensor Λ (CompletedTensor Δ D A) B →ₜ+
      CompletedTensor Λ (CompletedTensor Δ D A) B from
    ⟨DistribSMul.toAddMonoidHom _ r, continuous_const_smul r⟩).comp u
  suffices f = g from DFunLike.congr_fun this t
  apply nested_ext
  intro d a b
  change assoc (r • tmul Δ d (tmul Λ a b)) = r • assoc (tmul Δ d (tmul Λ a b))
  rw [← smul_tmul, assoc_tmul, assoc_tmul, smul_tmul, smul_tmul]

/-- The coefficient-linear associativity isomorphism. -/
def assocLinear :
    CompletedTensor Δ D (CompletedTensor Λ A B) ≃L[R]
      CompletedTensor Λ (CompletedTensor Δ D A) B :=
  ⟨assoc.toAddEquiv.toLinearEquiv assoc_smul, assoc.continuous, assoc.symm.continuous⟩

variable (R) in
/-- The linear associator on pure tensors. -/
theorem assocLinear_tmul (d : D) (a : A) (b : B) :
    assocLinear (R := R) (tmul Δ d (tmul Λ a b)) = tmul Λ (tmul Δ d a) b :=
  assoc_tmul d a b

end CompletedTensor

end CompletedGroupAlgebra
