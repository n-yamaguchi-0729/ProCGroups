/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomComposition
public import Nyll.ProCGroups.InverseSystems.Basic

/-!
# The inverse system of compact-open Hom spaces

Bundle the continuous linear structure of the maps of an inverse system of
modules and apply the covariant compact-open Hom functor.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R : Type*) [Ring R] {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S]

/-- Transition maps of a system of modules, bundled with linearity and continuity. -/
def transitionLinear {i j : I} (h : i ≤ j) : S.X j →L[R] S.X i where
  toFun := S.map h
  map_add' := IsAddGroupSystem.map_add (S := S) h
  map_smul' := IsModuleSystem.map_smul (S := S) h
  cont := S.continuous_map h

/-- Projection to a stage, bundled as a continuous linear map. -/
def projectionLinear (i : I) : S.inverseLimit →L[R] S.X i where
  toFun := S.projection i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := S.continuous_projection i

variable [∀ i, IsTopologicalAddGroup (S.X i)]

variable (B : Type*) [AddCommGroup B] [TopologicalSpace B] [Module R B]

/-- Apply the covariant Hom functor to an inverse system of modules. -/
abbrev inverseSystem : InverseSystem (I := I) where
  X i := CompactOpenHom R B (S.X i)
  topologicalSpace _ := inferInstance
  map h := postcomp B (transitionLinear R S h)
  continuous_map h := (postcomp B (transitionLinear R S h)).continuous
  map_id i := funext fun f ↦ ext fun x ↦ S.map_id_apply i (f x)
  map_comp h k := funext fun f ↦ ext fun x ↦ S.map_comp_apply h k (f x)

instance : IsAddGroupSystem (inverseSystem R S B) where
  map_zero h := map_zero (postcomp B (transitionLinear R S h))
  map_add h := map_add (postcomp B (transitionLinear R S h))
  map_neg h := map_neg (postcomp B (transitionLinear R S h))

/-- The homomorphism to the limit of the Hom spaces obtained by postcomposition
with each stage projection. -/
def projectHom : CompactOpenHom R B S.inverseLimit →ₜ+ (inverseSystem R S B).inverseLimit where
  toFun f := ⟨fun i ↦ postcomp B (projectionLinear R S i) f,
    fun i j h ↦ ext fun x ↦ S.projection_compatible (f x) i j h⟩
  map_zero' := Subtype.ext (funext fun i ↦ map_zero (postcomp B (projectionLinear R S i)))
  map_add' f g := Subtype.ext (funext fun i ↦ map_add (postcomp B (projectionLinear R S i)) f g)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ (postcomp B (projectionLinear R S i)).continuous

/-- The component of a projected map is the corresponding coordinate map. -/
theorem projectHom_apply (f : CompactOpenHom R B S.inverseLimit) (i : I) (x : B) :
    (projectHom R S B f).val i x = S.projection i (f x) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
