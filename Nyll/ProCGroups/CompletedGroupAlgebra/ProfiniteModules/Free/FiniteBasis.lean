/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.UniversalProperty

/-!
# Finite bases for free profinite modules

The module on a finite space with a designated vanishing set is the
coordinate module on its complement. No commutativity assumption on
the coefficient ring is needed.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R : Type*) [Ring R] {X : Type*} (Z : Set X)

/-- The coordinate module on the complement of the vanishing set. -/
abbrev Coordinates := {x : X // x ∉ Z} → R

/-- A generator is the corresponding coordinate vector, or zero on the
vanishing set. -/
def basis (x : X) : Coordinates R Z := by
  classical
  exact if h : x ∈ Z then 0 else Pi.single ⟨x, h⟩ (1 : R)

/-- A generator belonging to the vanishing set is zero. -/
theorem basis_zero {x : X} (hx : x ∈ Z) : basis R Z x = 0 := by
  classical
  rw [basis, dite_eq_left hx]

/-- The value of a coordinate vector on its own coordinate is one. -/
theorem basis_self (x : {x : X // x ∉ Z}) : basis R Z x.val x = 1 := by
  classical
  rw [basis, dite_eq_right x.property, Pi.single_eq_same]

/-- Distinct coordinates have zero pairing. -/
theorem basis_other {x y : {x : X // x ∉ Z}} (h : y ≠ x) :
    basis R Z x.val y = 0 := by
  classical
  rw [basis, dite_eq_right x.property, Pi.single_eq_of_ne h]

/-- Every vector on a finite basis is its usual sum of coordinate vectors. -/
theorem sum_basis [Fintype {x : X // x ∉ Z}] (u : Coordinates R Z) :
    ∑ x : {x : X // x ∉ Z}, u x • basis R Z x.val = u := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · rw [Pi.smul_apply, basis_self, smul_eq_mul, mul_one]
  · intro x _ hxy
    rw [Pi.smul_apply, basis_other R Z (Ne.symm hxy), smul_zero]
  · exact fun hy ↦ False.elim (hy (Finset.mem_univ y))

variable [Finite X]

/-- The coordinate vectors generate the whole finite free module algebraically. -/
theorem span_basis : Submodule.span R (Set.range (basis R Z)) = ⊤ := by
  let _ := Fintype.ofFinite {x : X // x ∉ Z}
  apply top_unique
  intro u _
  rw [← sum_basis R Z u]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x.val))

variable {R Z}
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [TopologicalSpace R]

/-- A pair of maps on finite coordinates is equal if it agrees on the
generators, including in the pointed case. -/
theorem coordinates_ext {f g : Coordinates R Z →L[R] N}
    (h : ∀ x, f (basis R Z x) = g (basis R Z x)) : f = g := by
  have he : Set.EqOn f.toLinearMap g.toLinearMap (Set.range (basis R Z)) := by
    rintro _ ⟨x, rfl⟩
    exact h x
  exact ContinuousLinearMap.ext fun u ↦ LinearMap.eqOn_span he
    (show u ∈ Submodule.span R (Set.range (basis R Z)) by rw [span_basis]; exact Submodule.mem_top)

end FreeModule

end CompletedGroupAlgebra
