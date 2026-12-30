/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.GroupUniversalProperty

/-!
# Surjective replacement of an inverse system of groups

The range of each projection carries a subgroup structure. Restricting
all transitions to these subgroups makes them surjective and preserves
the inverse limit as a topological group. No compactness is needed.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v

variable {I : Type u} [Preorder I] (S : InverseSystem.{u, v} (I := I))
  [∀ i, Group (S.X i)] [IsGroupSystem S]

/-- Restriction to the range subgroups of the projections. -/
def projectionRangeSystem : InverseSystem.{u, v} (I := I) := {
  X := fun i ↦ (S.groupProjection i).toMonoidHom.range
  topologicalSpace := fun _ ↦ inferInstance
  map := fun {i j} h x ↦ ⟨S.map h x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, (S.projection_compatible y i j h).symm.trans (congrArg (S.map h) hy)⟩⟩
  continuous_map := by
    intro i j h
    exact ((S.continuous_map h).comp continuous_subtypeVal).subtype_mk _
  map_id := by
    intro i
    funext x
    exact Subtype.ext (S.map_id_apply i x.val)
  map_comp := by
    intro i j k h g
    funext x
    exact Subtype.ext (S.map_comp_apply h g x.val)
}

/-- The stages of the range system are groups. -/
instance instGroupProjectionRangeSystem (i : I) : Group (S.projectionRangeSystem.X i) :=
  inferInstanceAs (Group (S.groupProjection i).toMonoidHom.range)

/-- Range restrictions of transition maps preserve the group operations. -/
instance instIsGroupSystemProjectionRangeSystem : IsGroupSystem S.projectionRangeSystem where
  map_one := fun h ↦ Subtype.ext (IsGroupSystem.map_one (S := S) h)
  map_mul := fun h x y ↦ Subtype.ext (IsGroupSystem.map_mul (S := S) h x.val y.val)
  map_inv := fun h x ↦ Subtype.ext (IsGroupSystem.map_inv (S := S) h x.val)

/-- Every map between projection ranges is surjective. -/
theorem surjective_projectionRangeSystem_map {i j : I} (h : i ≤ j) :
    Function.Surjective (S.projectionRangeSystem.map h) := by
  intro x
  obtain ⟨y, hy⟩ := x.property
  exact ⟨⟨S.projection j y, y, rfl⟩, Subtype.ext ((S.projection_compatible y i j h).trans hy)⟩

/-- The inverse limit is unchanged as a topological group after restricting
to the projection ranges. -/
def projectionRangeEquiv : S.inverseLimit ≃ₜ* S.projectionRangeSystem.inverseLimit where
  toFun x := ⟨fun i ↦ ⟨S.projection i x, x, rfl⟩,
    fun i j h ↦ Subtype.ext (S.projection_compatible x i j h)⟩
  invFun y := ⟨fun i ↦ (S.projectionRangeSystem.projection i y).val,
    fun i j h ↦ congrArg Subtype.val (S.projectionRangeSystem.projection_compatible y i j h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ (S.continuous_projection i).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦
    continuous_subtypeVal.comp (S.projectionRangeSystem.continuous_projection i)).subtype_mk _

end ProCGroups.InverseSystems.InverseSystem
