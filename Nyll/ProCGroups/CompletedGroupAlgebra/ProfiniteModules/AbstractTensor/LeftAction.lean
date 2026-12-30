/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.Functoriality

/-!
# Scalar actions on the abstract tensor product

An additional scalar action on the right module by module endomorphisms
acts on the algebraic tensor product. This includes an action by the
central coefficients of a profinite algebra.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]

/-- Left multiplication viewed as an endomorphism of the right module. -/
def actLeft (d : Δ) : A →ₗ[Λᵐᵒᵖ] A where
  toFun a := d • a
  map_add' x y := smul_add d x y
  map_smul' r x := smul_comm d r x

/-- The additive endomorphism induced by left multiplication. -/
def act (d : Δ) : AbstractTensor Λ A B →+ AbstractTensor Λ A B :=
  map (actLeft d) LinearMap.id

instance : Module Δ (AbstractTensor Λ A B) where
  smul d := act d
  one_smul t := DFunLike.congr_fun
    (show act (1 : Δ) = AddMonoidHom.id (AbstractTensor Λ A B) from
      AbstractTensor.ext fun a b ↦ congrArg (fun x ↦ tmul Λ x b) (one_smul Δ a)) t
  mul_smul d e t := DFunLike.congr_fun
    (show act (d * e) = (act d).comp (act e) from
      AbstractTensor.ext fun a b ↦ congrArg (fun x ↦ tmul Λ x b) (mul_smul d e a)) t
  smul_zero d := map_zero (act d)
  smul_add d := map_add (act d)
  add_smul d e t := DFunLike.congr_fun
    (show act (d + e) = act d + act e from AbstractTensor.ext fun a b ↦
      (congrArg (fun x ↦ tmul Λ x b) (add_smul d e a)).trans (add_tmul Λ _ _ _)) t
  zero_smul t := DFunLike.congr_fun
    (show act (0 : Δ) = (0 : AbstractTensor Λ A B →+ AbstractTensor Λ A B) from
      AbstractTensor.ext fun a b ↦
        (congrArg (fun x ↦ tmul Λ x b) (zero_smul Δ a)).trans (map_zero (tmulRight Λ b))) t

/-- A commuting left action operates on the first argument. -/
theorem smul_tmul (d : Δ) (a : A) (b : B) :
    tmul Λ (d • a) b = d • tmul Λ a b := rfl

end AbstractTensor

end CompletedGroupAlgebra
