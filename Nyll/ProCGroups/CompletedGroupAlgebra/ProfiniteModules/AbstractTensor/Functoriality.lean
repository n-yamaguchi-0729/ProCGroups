/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.UniversalProperty

/-!
# Functoriality of the abstract tensor product

Linear maps in the two factors give an additive map of tensor products.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable {C : Type*} [AddCommGroup C] [Module Λᵐᵒᵖ C]
variable {D : Type*} [AddCommGroup D] [Module Λ D]

variable (f : A →ₗ[Λᵐᵒᵖ] C) (g : B →ₗ[Λ] D)

/-- Tensoring the values of two linear maps gives a balanced map. -/
theorem balanced_map : Balanced Λ (fun a b ↦ tmul Λ (f a) (g b)) where
  add_left a a' b := by rw [map_add, add_tmul]
  add_right a b b' := by rw [map_add, tmul_add]
  balance r a b := by rw [map_smul, map_smul, tmul_balance]

/-- The tensor product of two linear maps. -/
def map : AbstractTensor Λ A B →+ AbstractTensor Λ C D :=
  (balanced_map f g).lift

/-- The tensor map acts componentwise on pure tensors. -/
theorem map_tmul (a : A) (b : B) :
    map f g (tmul Λ a b) = tmul Λ (f a) (g b) := rfl

/-- Tensoring identity maps gives the identity. -/
theorem map_id :
    map (LinearMap.id (R := Λᵐᵒᵖ) (M := A)) (LinearMap.id (R := Λ) (M := B)) =
      AddMonoidHom.id _ :=
  AbstractTensor.ext fun _ _ ↦ rfl

variable {E : Type*} [AddCommGroup E] [Module Λᵐᵒᵖ E]
variable {F : Type*} [AddCommGroup F] [Module Λ F]

/-- Tensor maps respect composition in the two variables. -/
theorem map_comp (f' : C →ₗ[Λᵐᵒᵖ] E) (g' : D →ₗ[Λ] F) :
    (map f' g').comp (map f g) = map (f'.comp f) (g'.comp g) :=
  AbstractTensor.ext fun _ _ ↦ rfl

/-- Tensor products of surjections are surjective. -/
theorem map_surjective (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (map f g) := by
  intro t
  induction t using inductionOn with
  | pure c d =>
    obtain ⟨a, rfl⟩ := hf c
    obtain ⟨b, rfl⟩ := hg d
    exact ⟨tmul Λ a b, rfl⟩
  | add s t hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, map_add _ _ _⟩

end AbstractTensor

end CompletedGroupAlgebra
