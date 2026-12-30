/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedFunctor
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.OpenStabilizers

/-!
# Fixed points of coinduced continuous functions

Invariance under right translation is precisely constancy. Evaluation
at the identity therefore identifies the fixed subgroup with the
coefficient group, naturally and topologically.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

namespace Coinduced

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- An invariant function takes its value at the identity everywhere. -/
theorem fixed_apply {f : Coinduced G E}
    (hf : f ∈ fixed (Coinduced G E) (⊤ : Subgroup G)) (x : G) :
    f.toMap x = evaluate f := by
  have h : x • f = f := hf x (Subgroup.mem_top _)
  have he := congrArg (fun a ↦ a.toMap 1) h
  rw [smul_apply, one_mul] at he
  exact he

variable (G E)

/-- Constant functions realize the inverse of evaluation. -/
def constant : E →ₜ+ Coinduced G E where
  toFun x := ofMap (ContinuousMap.const G x)
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  continuous_toFun := continuous_of_uncurry _ continuous_fst

/-- The fixed subgroup is topologically isomorphic to the coefficient
group. -/
def fixedEquiv : fixed (Coinduced G E) (⊤ : Subgroup G) ≃ₜ+ E where
  toFun f := evaluate f.val
  invFun x := ⟨constant G E x, fun _ _ ↦ ext fun _ ↦ rfl⟩
  left_inv f := Subtype.ext (ext fun x ↦ (fixed_apply f.property x).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := evaluate.continuous.comp continuous_subtypeVal
  continuous_invFun := (constant G E).continuous.subtype_mk _

variable {G E}

/-- Evaluation commutes with coinduction on morphisms. -/
theorem evaluate_map {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] (f : E →ₜ+ B) (a : Coinduced G E) :
    evaluate ((map G f).val a) = f (evaluate a) := rfl

end Coinduced

end GroupModule

end CompletedGroupAlgebra
