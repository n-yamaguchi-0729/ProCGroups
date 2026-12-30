/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.DualTransport
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.NestedPairings

/-!
# Associativity of the completed tensor product

Dualize the equivalence on balanced pairings to obtain the canonical
isomorphism of completed tensor products (Ribes–Zalesskii,
Proposition 5.5.4(d)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open CompactOpenHom

attribute [local instance] sourceModule SecondAction.module SecondAction.continuousConstSMul
  SMulCommClass.symm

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

/-- The associativity isomorphism of completed tensor products. -/
def assoc :
    CompletedTensor Δ D (CompletedTensor Λ A B) ≃ₜ+
      CompletedTensor Λ (CompletedTensor Δ D A) B :=
  ModuleDual.pullEquiv (assocPairing (Δ := Δ) (Λ := Λ) (D := D) (A := A) (B := B))

/-- The associator is determined by rebracketing pure tensors. -/
theorem assoc_tmul (d : D) (a : A) (b : B) :
    assoc (tmul Δ d (tmul Λ a b)) = tmul Λ (tmul Δ d a) b :=
  CompletedTensor.ext fun g ↦ assocPairing_eval g d a b

/-- Inverse rebracketing of pure tensors. -/
theorem assoc_symm_tmul (d : D) (a : A) (b : B) :
    assoc.symm (tmul Λ (tmul Δ d a) b) = tmul Δ d (tmul Λ a b) :=
  (ContinuousAddEquiv.symm_apply_eq _).mpr (assoc_tmul d a b).symm

omit [CompactSpace Δ] in
/-- Compatibility of the two bracketings on pure triples determines
the map out of a nested product. -/
theorem nested_ext {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {f g : CompletedTensor Δ D (CompletedTensor Λ A B) →ₜ+ M}
    (h : ∀ d a b, f (tmul Δ d (tmul Λ a b)) = g (tmul Δ d (tmul Λ a b))) : f = g := by
  apply addHom_ext
  intro d t
  have he : f.comp (tmulLeft Δ d) = g.comp (tmulLeft Δ d) :=
    addHom_ext (h d)
  exact DFunLike.congr_fun he t

end CompletedTensor

end CompletedGroupAlgebra
