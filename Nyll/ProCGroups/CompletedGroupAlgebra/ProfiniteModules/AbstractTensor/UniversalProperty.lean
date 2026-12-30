/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.Quotient

/-!
# Universal property of the abstract tensor product

A balanced biadditive map to an abelian group has a unique additive
lift to the tensor product over a possibly noncommutative ring.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

open scoped TensorProduct

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable {M : Type*} [AddCommGroup M]

variable (Λ) in
/-- The algebraic part of middle linearity. -/
structure Balanced (f : A → B → M) : Prop where
  /-- Additivity on the right module. -/
  add_left : ∀ a a' b, f (a + a') b = f a b + f a' b
  /-- Additivity on the left module. -/
  add_right : ∀ a b b', f a (b + b') = f a b + f a b'
  /-- The two actions yield the same scalar multiple inside the pairing. -/
  balance : ∀ (r : Λ) a b, f (MulOpposite.op r • a) b = f a (r • b)

namespace Balanced

variable {f : A → B → M}

/-- The underlying biadditive map. -/
def toHom (h : Balanced Λ f) : A →+ B →+ M :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (f a) (h.add_right a))
    (fun a a' ↦ AddMonoidHom.ext (h.add_left a a'))

/-- Lift the pairing to the integer tensor product. -/
def intLift (h : Balanced Λ f) : A ⊗[ℤ] B →+ M :=
  TensorProduct.liftAddHom h.toHom fun z a b ↦
    (DFunLike.congr_fun (map_zsmul h.toHom z a) b).trans (map_zsmul (h.toHom a) z b).symm

/-- The scalar balancing relations lie in the kernel. -/
theorem relations_le_ker (h : Balanced Λ f) :
    tensorRelations Λ A B ≤ h.intLift.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨⟨r, a, b⟩, rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [map_sub]
  exact sub_eq_zero.mpr (h.balance r a b)

/-- The induced additive homomorphism on the balanced tensor product. -/
def lift (h : Balanced Λ f) : AbstractTensor Λ A B →+ M :=
  QuotientAddGroup.lift _ h.intLift h.relations_le_ker

/-- Evaluation on a generator. -/
theorem lift_tmul (h : Balanced Λ f) (a : A) (b : B) :
    h.lift (tmul Λ a b) = f a b := rfl

/-- The universal property. -/
theorem existsUnique_lift (h : Balanced Λ f) :
    ∃! g : AbstractTensor Λ A B →+ M, ∀ a b, g (tmul Λ a b) = f a b :=
  ⟨h.lift, h.lift_tmul, fun _ hg ↦ AbstractTensor.ext hg⟩

end Balanced

variable (Λ)

/-- Pure tensor with the first argument fixed. -/
def tmulLeft (a : A) : B →+ AbstractTensor Λ A B :=
  AddMonoidHom.mk' (tmul Λ a) (tmul_add Λ a)

/-- Pure tensor with the second argument fixed. -/
def tmulRight (b : B) : A →+ AbstractTensor Λ A B :=
  AddMonoidHom.mk' (fun a ↦ tmul Λ a b) (fun a a' ↦ add_tmul Λ a a' b)

end AbstractTensor

end CompletedGroupAlgebra
