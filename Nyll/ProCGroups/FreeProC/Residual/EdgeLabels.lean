/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Nyll.ProCGroups.WreathProducts

/-!
# Labeling the edges of a quotient of the free group

The regular wreath product records the product of labels along a
path. In the positive orientation only steps leaving the identity
are labeled, and in the negative orientation only positive steps
arriving there are labeled. Inverse steps read the inverse labels.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Residual

open WreathProducts
open FreeGroup hiding map_mul map_inv map_one

universe u

variable {X H A : Type u} [Group H] [Group A] (p : FreeGroup X →* H)
    (a : X → A) (b : Bool)

/-- Each positive generator carries a label at just one edge. -/
def edge (x : X) : PermutationalWreathProduct A H H := by
  classical
  exact ⟨fun h ↦ if (if b then h else (p (of x))⁻¹ * h) = 1 then a x else 1, p (of x)⟩

/-- Wreath-product lift of the quotient map. -/
def path : FreeGroup X →* PermutationalWreathProduct A H H :=
  FreeGroup.lift (edge p a b)

/-- Forgetting the labels recovers the given quotient homomorphism. -/
theorem path_right (w : FreeGroup X) : (path p a b w).right = p w := by
  have h : SemidirectProduct.rightHom.comp (path p a b) = p := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, path, lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

/-- The accumulated label of a path starting at the identity. -/
def label (w : FreeGroup X) : A := (path p a b w).left 1

/-- Concatenation reads the second label at the endpoint of the first path. -/
theorem label_mul (w v : FreeGroup X) :
    label p a b (w * v) = label p a b w * (path p a b v).left (p w)⁻¹ := by
  unfold label
  rw [map_mul, permutationalWreathProduct_mul_left_apply, path_right, smul_eq_mul, mul_one]

/-- Accumulated labels define an ordinary group homomorphism on the
subgroup of loops. -/
def loopHom : p.ker →* A where
  toFun w := label p a b w.val
  map_one' := by
    change (path p a b 1).left 1 = 1
    rw [map_one]
    rfl
  map_mul' w v := by
    change label p a b (w.val * v.val) = _
    rw [label_mul, MonoidHom.mem_ker.mp w.property, inv_one]
    rfl

/-- The contribution of a single directed edge reached after a path
whose image is `r`. Its initial or final vertex detects the label,
according to the sign of the step and the chosen orientation. -/
theorem step (x : X) (s : Bool) (r : H) :
    (path p a b (mk [(x, s)])).left r⁻¹ =
      open Classical in
      if (if s = b then r else r * p (mk [(x, s)])) = 1 then
        (if s then a x else (a x)⁻¹) else 1 := by
  classical
  cases s <;> cases b <;>
    simp only [mk_eq_of, mk_eq_inv_of, path, map_inv, lift_apply_of,
      permutationalWreathProduct_inv_left_apply, smul_eq_mul, edge,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, inv_mul_cancel_left,
      ← mul_inv_rev, inv_eq_one, apply_ite Inv.inv, inv_one]
  rw [mul_inv_eq_one, mul_inv_eq_one, eq_comm (a := p (of x))]

end ProCGroups.FreeProC.Residual
