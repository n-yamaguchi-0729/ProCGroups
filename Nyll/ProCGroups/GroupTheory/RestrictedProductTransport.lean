/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Coordinate transport for restricted products with identity subgroups

Transport along an equivalence of the index types preserves the actual
cofinite support condition. This common construction applies both to full
local factors and to their specified subgroups. The ray-class consumer
uses this same construction instead of repeating its coordinate proof.
-/

@[expose] public section

open Filter

namespace RestrictedProduct

universe uι uκ uG uH

variable {ι : Type uι} {κ : Type uκ} {G : ι → Type uG} {H : κ → Type uH}
  [∀ i, Group (G i)] [∀ j, Group (H j)]

/-- Coordinate equivalences give an equivalence of the original restricted
products with identity restricting subgroups, retaining finite support. -/
def bottomMulEquiv (e : ι ≃ κ) (φ : ∀ i, G i ≃* H (e i)) :
    (Πʳ i, [G i, (⊥ : Subgroup (G i))]) ≃*
      (Πʳ j, [H j, (⊥ : Subgroup (H j))]) where
  toFun a := ⟨e.piCongr (fun i => (φ i).toEquiv) a.val, by
    filter_upwards [e.symm.injective.tendsto_cofinite.eventually a.property] with j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    have hi : a i = 1 := by
      have hi' : a (e.symm (e i)) = 1 := Subgroup.mem_bot.mp hj
      exact Eq.mp (congrArg (fun k : ι => a.val k = 1) (e.symm_apply_apply i)) hi'
    exact Subgroup.mem_bot.mpr
      ((Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) a.val i).trans
        ((congrArg (φ i) hi).trans (map_one (φ i))))⟩
  invFun b := ⟨fun i => (φ i).symm (b (e i)), by
    filter_upwards [e.injective.tendsto_cofinite.eventually b.property] with i hi
    have hi' : b (e i) = 1 := Subgroup.mem_bot.mp hi
    exact Subgroup.mem_bot.mpr
      ((congrArg (φ i).symm hi').trans (map_one (φ i).symm))⟩
  left_inv a := by
    apply RestrictedProduct.ext
    intro i
    exact (congrArg (φ i).symm
      (Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) a.val i)).trans
        ((φ i).symm_apply_apply (a i))
  right_inv b := by
    apply RestrictedProduct.ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact (Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv)
      (fun i => (φ i).symm (b (e i))) i).trans
        ((φ i).apply_symm_apply (b (e i)))
  map_mul' a b := by
    apply RestrictedProduct.ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    have ha := Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) a.val i
    have hb := Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) b.val i
    exact (Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) (a * b).val i).trans
      ((map_mul (φ i) (a i) (b i)).trans (congrArg₂ (fun x y : H (e i) => x * y)
        ha.symm hb.symm))

/-- At matched indices, transport is the same supplied coordinate equivalence. -/
theorem bottomMulEquiv_apply (e : ι ≃ κ) (φ : ∀ i, G i ≃* H (e i))
    (a : Πʳ i, [G i, (⊥ : Subgroup (G i))]) (i : ι) :
    bottomMulEquiv e φ a (e i) = φ i (a i) :=
  Equiv.piCongr_apply_apply e (fun i => (φ i).toEquiv) a.val i

/-- The inverse reads the same matched coordinate through the inverse map. -/
theorem bottomMulEquiv_symm_apply (e : ι ≃ κ) (φ : ∀ i, G i ≃* H (e i))
    (b : Πʳ j, [H j, (⊥ : Subgroup (H j))]) (i : ι) :
    (bottomMulEquiv e φ).symm b i = (φ i).symm (b (e i)) := rfl

end RestrictedProduct
