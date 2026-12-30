/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Lifting
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity

/-!
# Inducing an inverse system of free pointed pro-`C` groups

For varieties any pointed transition works. For arbitrary formations
surjective transitions always induce compatible epimorphisms.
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

include hl in
/-- Each transition between pointed spaces induces a homomorphism on
free groups if the formation is hereditary or this transition is onto. -/
theorem exists_transition {i j : I} (h : i ≤ j) :
    ∃ f : groupOn hC {S.projection j x₀} →ₜ* groupOn hC {S.projection i x₀},
      ∀ x, f (generator hC {S.projection j x₀} x) =
        generator hC {S.projection i x₀} (S.map h x) := by
  let a := pointedFree hC (S.projection j x₀)
  let b := pointedFree hC (S.projection i x₀)
  have hb := S.projection_compatible x₀ i j h
  rcases hl h with hV | hs
  · exact ⟨a.map hV b _ (S.continuous_map h) hb,
      a.map_apply hV b _ (S.continuous_map h) hb⟩
  let κ := generator hC {S.projection i x₀}
  have hc := b.continuous_ι.comp (S.continuous_map h)
  have hb' : κ (S.map h (S.projection j x₀)) = 1 := (congrArg κ hb).trans b.map_base
  have hg : TopologicallyGenerates (Set.range (κ ∘ S.map h)) := by
    rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]
    exact b.generates_range
  exact ⟨a.lift b.hasOpenNormalBasisInClass _ hc hb' hg,
    a.lift_apply b.hasOpenNormalBasisInClass _ hc hb' hg⟩

/-- The induced transition homomorphism on the pointed free groups. -/
def transition {i j : I} (h : i ≤ j) :
    groupOn hC {S.projection j x₀} →ₜ* groupOn hC {S.projection i x₀} :=
  (exists_transition hC S x₀ hl h).choose

/-- A transition sends each marked generator to its prescribed image. -/
@[simp]
theorem transition_apply {i j : I} (h : i ≤ j) (x : S.X j) :
    transition hC S x₀ hl h (generator hC {S.projection j x₀} x) =
      generator hC {S.projection i x₀} (S.map h x) :=
  (exists_transition hC S x₀ hl h).choose_spec x

/-- A surjection of pointed spaces induces a surjective transition. -/
theorem transition_surjective {i j : I} (h : i ≤ j) (hs : Function.Surjective (S.map h)) :
    Function.Surjective (transition hC S x₀ hl h) := by
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range _
    (generates_generator hC {S.projection i x₀})
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hs x
  exact ⟨_, transition_apply hC S x₀ hl h y⟩

end ProCGroups.FreeProC.Space
