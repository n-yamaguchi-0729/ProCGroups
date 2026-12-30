/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.PointedSystem

/-!
# The system of pointed free groups and its generating morphism
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Space

open FiniteGroupClass Generation InverseSystems ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {I : Type u} [Preorder I] (S : InverseSystem.{u, u} (I := I))
    (x₀ : S.inverseLimit)
    (hl : ∀ {i j : I} (h : i ≤ j), C.Variety ∨ Function.Surjective (S.map h))

/-- The transition on each stage is the identity. -/
theorem transition_id (i : I) :
    transition hC S x₀ hl (le_rfl : i ≤ i) = ContinuousMonoidHom.id _ := by
  apply (pointedFree hC (S.projection i x₀)).hom_ext
  intro x
  rw [transition_apply, S.map_id_apply]
  rfl

/-- Induced free-group transitions compose along the indexing order. -/
theorem transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (transition hC S x₀ hl hij).comp (transition hC S x₀ hl hjk) =
      transition hC S x₀ hl (hij.trans hjk) := by
  apply (pointedFree hC (S.projection k x₀)).hom_ext
  intro x
  rw [ContinuousMonoidHom.comp_toFun, transition_apply, transition_apply, transition_apply,
    S.map_comp_apply]

/-- The inverse system obtained by taking free groups on the pointed stages. -/
abbrev freeSystem : InverseSystem (I := I) where
  X i := groupOn hC {S.projection i x₀}
  topologicalSpace _ := inferInstance
  map h := transition hC S x₀ hl h
  continuous_map h := (transition hC S x₀ hl h).continuous
  map_id i := funext (DFunLike.congr_fun (transition_id hC S x₀ hl i))
  map_comp hij hjk := funext (DFunLike.congr_fun (transition_comp hC S x₀ hl hij hjk))

instance : IsGroupSystem (freeSystem hC S x₀ hl) where
  map_one h := map_one (transition hC S x₀ hl h)
  map_mul h := map_mul (transition hC S x₀ hl h)
  map_inv h := map_inv (transition hC S x₀ hl h)

/-- The generating morphism from the spaces to their free groups. -/
def generatorMorphism : S.Morphism (freeSystem hC S x₀ hl) where
  map i := generator hC {S.projection i x₀}
  continuous_map i := continuous_generator hC {S.projection i x₀}
  comm h := funext (transition_apply hC S x₀ hl h)

end ProCGroups.FreeProC.Space
