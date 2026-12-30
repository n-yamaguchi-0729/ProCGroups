/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.FinitePushforward

/-!
# The inverse system of finite coordinate modules

For a presentation by finite spaces, project the vanishing set to each
stage. The finite coordinate modules with their pushforward maps form an
inverse system of topological modules.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {I : Type*} [Preorder I] (S : InverseSystem (I := I)) [∀ i, Finite (S.X i)]
  (Z : Set S.inverseLimit)

omit [∀ i, Finite (S.X i)] in
/-- Each transition preserves projected vanishing sets. -/
theorem mapsTo_projected {i j : I} (h : i ≤ j) :
    Set.MapsTo (S.map h) (S.projection j '' Z) (S.projection i '' Z) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, (S.projection_compatible x i j h).symm⟩

/-- The transition map between the free coordinate modules of two stages. -/
abbrev coordinateMap {i j : I} (h : i ≤ j) :=
  pushforward R (S.projection j '' Z) (S.projection i '' Z) (S.map h)

/-- The inverse system of the finite free coordinate modules. -/
abbrev coordinateSystem : InverseSystem (I := I) where
  X i := Coordinates R (S.projection i '' Z)
  topologicalSpace _ := inferInstance
  map h := coordinateMap R S Z h
  continuous_map h := (coordinateMap R S Z h).continuous
  map_id i := by
    change ⇑(pushforward R _ _ (S.map _)) = id
    rw [S.map_id, pushforward_id]
    rfl
  map_comp {i j k} h l := by
    change ⇑((coordinateMap R S Z h).comp (coordinateMap R S Z l)) = _
    unfold coordinateMap
    rw [pushforward_comp R _ _ _ (mapsTo_projected S Z l) (mapsTo_projected S Z h), S.map_comp]

instance : IsAddGroupSystem (coordinateSystem R S Z) where
  map_zero h := map_zero (coordinateMap R S Z h)
  map_add h := map_add (coordinateMap R S Z h)
  map_neg h := map_neg (coordinateMap R S Z h)

instance : IsModuleSystem R (coordinateSystem R S Z) where
  map_smul h := map_smul (coordinateMap R S Z h)

/-- The candidate free module obtained by taking the inverse limit of
the coordinate modules. -/
abbrev LimitModule := (coordinateSystem R S Z).inverseLimit

/-- The compatible family of finite coordinate vectors of a point. -/
def limitBasis (x : S.inverseLimit) : LimitModule R S Z :=
  ⟨fun i ↦ basis R (S.projection i '' Z) (S.projection i x), fun i j h ↦ by
    change coordinateMap R S Z h (basis R _ _) = _
    unfold coordinateMap
    rw [pushforward_basis R _ _ (mapsTo_projected S Z h), S.projection_compatible]⟩

/-- The generator map vanishes on the designated subset. -/
theorem limitBasis_zero {x : S.inverseLimit} (hx : x ∈ Z) : limitBasis R S Z x = 0 :=
  Subtype.ext (funext fun i ↦ basis_zero R (S.projection i '' Z) ⟨x, hx, rfl⟩)

/-- Each component of the generator map is the finite basis at that stage. -/
theorem limitBasis_apply (x : S.inverseLimit) (i : I) :
    (limitBasis R S Z x).val i = basis R (S.projection i '' Z) (S.projection i x) := rfl

/-- Continuity of the canonical generator map. -/
theorem continuous_limitBasis [∀ i, DiscreteTopology (S.X i)] : Continuous (limitBasis R S Z) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := basis R (S.projection i '' Z))).comp
      (S.continuous_projection i)

end FreeModule

end CompletedGroupAlgebra
