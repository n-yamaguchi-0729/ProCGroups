/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.FiniteBasis

/-!
# Extending from a finite set of generators

Every function on finite generators extends by the coordinate sum.
When it vanishes on the prescribed set this gives a unique extension to
the corresponding free module, for any topological target module.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable {R X : Type*} [Ring R] [TopologicalSpace R] [Finite X] (Z : Set X)
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [ContinuousSMul R N] [ContinuousAdd N]

variable (R) in
/-- The continuous linear combination map associated to a finite family. -/
def finiteLift (f : X → N) : Coordinates R Z →L[R] N := by
  let _ := Fintype.ofFinite {x : X // x ∉ Z}
  exact {
    toFun u := ∑ x : {x : X // x ∉ Z}, u x • f x.val
    map_add' := by
      intro u v
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r u
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    cont := continuous_finsetSum _ fun x _ ↦ (continuous_apply x).smul continuous_const }

variable (R) in
/-- Extending a function vanishing on the designated subset agrees with it
on the finite generators. -/
theorem finiteLift_basis (f : X → N) (hf : ∀ x ∈ Z, f x = 0) (x : X) :
    finiteLift R Z f (basis R Z x) = f x := by
  by_cases hx : x ∈ Z
  · rw [basis_zero R Z hx, map_zero, hf x hx]
  let y : {x : X // x ∉ Z} := ⟨x, hx⟩
  let _ := Fintype.ofFinite {x : X // x ∉ Z}
  change ∑ t : {x : X // x ∉ Z}, basis R Z y.val t • f t.val = f y.val
  rw [Finset.sum_eq_single y]
  · rw [basis_self, one_smul]
  · intro t _ ht
    rw [basis_other R Z ht, zero_smul]
  · exact fun hy ↦ False.elim (hy (Finset.mem_univ y))

variable (R N) [TopologicalSpace X] in
/-- The coordinate module has the universal property of the free module on
a finite space, with the designated generators set to zero. -/
theorem hasLiftTo_coordinates : HasLiftTo R Z (basis R Z) N := by
  intro f _ hf
  refine ⟨finiteLift R Z f, finiteLift_basis R Z f hf, ?_⟩
  exact fun g hg ↦ coordinates_ext fun x ↦ (hg x).trans (finiteLift_basis R Z f hf x).symm

end FreeModule

end CompletedGroupAlgebra
