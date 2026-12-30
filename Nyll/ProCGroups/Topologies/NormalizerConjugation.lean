/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Group

/-!
# Continuous conjugation on an actually normalized subgroup

Conjugation by a normalizer element is constructed on the original subgroup, without
requiring it to be normal in the whole ambient group.
-/

@[expose] public section

namespace ProCGroups.Subgroup

universe u

/-- Conjugation by an actual normalizing element on the original subgroup. -/
def conjNormalizerContinuousMulEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (g : G) (hg : g ∈ Subgroup.normalizer (H : Set G)) : H ≃ₜ* H where
  toMulEquiv :=
    { toFun x := ⟨g * x.val * g⁻¹, (Subgroup.mem_set_normalizer_iff.mp hg x.val).mp x.property⟩
      invFun x := ⟨g⁻¹ * x.val * g, by
        change g⁻¹ * x.val * g ∈ (H : Set G)
        have hi := (Subgroup.normalizer (H : Set G)).inv_mem hg
        simpa only [inv_inv] using
          (Subgroup.mem_set_normalizer_iff.mp hi x.val).mp x.property⟩
      left_inv x := Subtype.ext (by change g⁻¹ * (g * x.val * g⁻¹) * g = x.val; group)
      right_inv x := Subtype.ext (by change g * (g⁻¹ * x.val * g) * g⁻¹ = x.val; group)
      map_mul' x y := Subtype.ext (by
        change g * (x.val * y.val) * g⁻¹ =
          (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
        group) }
  continuous_toFun :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _

/-- Evaluation retains the original ambient conjugation. -/
theorem conjNormalizerContinuousMulEquiv_coe
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (g : G) (hg : g ∈ Subgroup.normalizer (H : Set G)) (x : H) :
    (conjNormalizerContinuousMulEquiv H g hg x : G) = g * x.val * g⁻¹ := rfl

end ProCGroups.Subgroup
