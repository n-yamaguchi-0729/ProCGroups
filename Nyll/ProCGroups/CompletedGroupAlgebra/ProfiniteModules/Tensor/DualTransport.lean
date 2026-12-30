/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.CharacterExactness

/-!
# Transport of character groups

Use inverse images of characters to transport duals of topological
abelian groups along a topological additive isomorphism. This is
contravariant with no additional scalar assumptions.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDual

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable [TopologicalSpace M] [TopologicalSpace N]
variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]

/-- Character pullback is continuous in the compact-open topology. -/
theorem continuous_pullHom (f : M →ₜ+ N) : Continuous (pullHom f) :=
  (map (show M →L[ℤ] N from ⟨f.toAddMonoidHom.toIntLinearMap, f.continuous⟩)).continuous

/-- A topological additive equivalence induces a topological additive
equivalence in the other direction on characters. -/
def pullEquiv (e : M ≃ₜ+ N) : ModuleDual N ≃ₜ+ ModuleDual M :=
  let f : M →ₜ+ N := ⟨e.toAddEquiv.toAddMonoidHom, e.continuous⟩
  let g : N →ₜ+ M := ⟨e.symm.toAddEquiv.toAddMonoidHom, e.symm.continuous⟩
  { toFun := pullHom f
    invFun := pullHom g
    left_inv χ := ext fun y ↦ congrArg χ.eval (e.apply_symm_apply y)
    right_inv χ := ext fun x ↦ congrArg χ.eval (e.symm_apply_apply x)
    map_add' := _root_.map_add (pullHom f)
    continuous_toFun := continuous_pullHom f
    continuous_invFun := continuous_pullHom g }

/-- The transported character is composition with the equivalence. -/
theorem pullEquiv_eval (e : M ≃ₜ+ N) (χ : ModuleDual N) (x : M) :
    (pullEquiv e χ).eval x = χ.eval (e x) := rfl

end ModuleDual

end CompletedGroupAlgebra
