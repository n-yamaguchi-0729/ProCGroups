/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDirectLimit

/-!
# Transport of a direct limit by stagewise additive equivalences

A compatible family of additive equivalences induces an additive equivalence
of the direct limits, computed on representatives. This will allow a change
of scalar rings at each index in a Hom diagram.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDirectLimit

variable {I : Type*} [Preorder I] [IsDirectedOrder I]
  {A B : I → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  (f : ∀ i j : I, i ≤ j → A i →+ A j) (g : ∀ i j : I, i ≤ j → B i →+ B j)
  [DirectedSystem A (f · · ·)] [DirectedSystem B (g · · ·)]
  (e : ∀ i, A i ≃+ B i)
  (he : ∀ i j h x, g i j h (e i x) = e j (f i j h x))

include he in
omit [IsDirectedOrder I] [DirectedSystem A (f · · ·)] [DirectedSystem B (g · · ·)] in
/-- Compatibility in the reverse direction. -/
theorem symm_transition (i j : I) (h : i ≤ j) (x : B i) :
    f i j h ((e i).symm x) = (e j).symm (g i j h x) := by
  apply (e j).injective
  rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Equivalent additive systems have isomorphic direct limits. -/
def transport : DirectLimit A f ≃+ DirectLimit B g where
  toFun := DirectLimit.map f g (fun i ↦ e i) he
  invFun := DirectLimit.map g f (fun i ↦ (e i).symm) (symm_transition f g e he)
  left_inv := DirectLimit.induction f fun i x ↦ by
    change (⟦⟨i, (e i).symm (e i x)⟩⟧ : DirectLimit A f) = ⟦⟨i, x⟩⟧
    rw [AddEquiv.symm_apply_apply]
  right_inv := DirectLimit.induction g fun i x ↦ by
    change (⟦⟨i, e i ((e i).symm x)⟩⟧ : DirectLimit B g) = ⟦⟨i, x⟩⟧
    rw [AddEquiv.apply_symm_apply]
  map_add' := DirectLimit.induction₂ f fun i x y ↦ by
    rw [DirectLimit.add_def, DirectLimit.map_def, DirectLimit.map_def, DirectLimit.map_def,
      DirectLimit.add_def, map_add]

/-- Transport on a representative changes only the stage element. -/
theorem transport_apply (i : I) (x : A i) :
    transport f g e he ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧ := rfl

end ModuleDirectLimit

end CompletedGroupAlgebra
