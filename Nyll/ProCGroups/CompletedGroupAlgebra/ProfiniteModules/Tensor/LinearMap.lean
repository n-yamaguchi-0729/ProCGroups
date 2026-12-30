/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Map

/-!
# Linearity of induced tensor homomorphisms

A homomorphism of bimodules induces a linear map for the additional
coefficient ring. In particular this gives the maps of profinite
coefficient modules of Ribes–Zalesskii, Proposition 5.5.3(a,f).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

section Maps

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

/-- The linear map induced by a bimodule homomorphism and a left-module
homomorphism. -/
def mapLinear (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)
    (hf : ∀ (r : Δ) a, f (r • a) = r • f a) :
    CompletedTensor Λ A B →L[Δ] CompletedTensor Λ C D :=
  (middleLinear_map f g).linearLift (fun r a b ↦ by rw [hf, smul_tmul])

/-- The underlying additive map of the linear tensor map. -/
theorem mapLinear_apply (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)
    (hf : ∀ (r : Δ) a, f (r • a) = r • f a) (t : CompletedTensor Λ A B) :
    mapLinear f g hf t = map f g t := rfl

/-- The linear map acts componentwise on a pure tensor. -/
theorem mapLinear_tmul (f : A →L[Λᵐᵒᵖ] C) (g : B →L[Λ] D)
    (hf : ∀ (r : Δ) a, f (r • a) = r • f a) (a : A) (b : B) :
    mapLinear f g hf (tmul Λ a b) = tmul Λ (f a) (g b) :=
  map_tmul f g a b

variable (A Δ) in
/-- Tensor a left-module homomorphism with a fixed bimodule. -/
def mapRight (g : B →L[Λ] D) : CompletedTensor Λ A B →L[Δ] CompletedTensor Λ A D :=
  mapLinear (ContinuousLinearMap.id Λᵐᵒᵖ A) g (fun _ _ ↦ rfl)

/-- The map tensoring a left-module homomorphism acts in the second
variable. -/
theorem mapRight_tmul (g : B →L[Λ] D) (a : A) (b : B) :
    mapRight A Δ g (tmul Λ a b) = tmul Λ a (g b) :=
  map_tmul (ContinuousLinearMap.id Λᵐᵒᵖ A) g a b

end Maps

section

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A] [Module Δ A]
variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [Module Λᵐᵒᵖ C] [Module Δ C]

/-- The scalar compatibility for the linear map follows automatically
when both scalar actions are restricted from the right via the same
coefficient map. -/
theorem mapLinear_of_restriction (f : A →L[Λᵐᵒᵖ] C) (ι : Δ → Λ)
    (hA : ∀ (r : Δ) (a : A), r • a = MulOpposite.op (ι r) • a)
    (hC : ∀ (r : Δ) (c : C), r • c = MulOpposite.op (ι r) • c)
    (r : Δ) (a : A) : f (r • a) = r • f a := by
  rw [hA, hC, map_smul]

end

end CompletedTensor

end CompletedGroupAlgebra
