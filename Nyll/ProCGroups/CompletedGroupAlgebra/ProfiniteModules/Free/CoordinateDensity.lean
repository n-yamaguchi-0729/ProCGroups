/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CoordinateSystem
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProjectionStabilization
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseSystem

/-!
# Density of finite linear combinations in the coordinate limit

Every coordinate of a compatible family lies in the span of the projections
of limit generators. Directedness then gives density of the span of these
generators in the whole limit, without surjectivity of stage transitions.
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

variable [IsDirectedOrder I] [∀ i, DiscreteTopology (S.X i)]

/-- Each limit vector can be matched at any specified stage by a finite
combination of limit generators. -/
theorem exists_span_same_projection (v : LimitModule R S Z) (i : I) :
    ∃ u ∈ Submodule.span R (Set.range (limitBasis R S Z)), u.val i = v.val i := by
  obtain ⟨j, h, he⟩ := exists_stage_range_eq S i
  let π := (CompactOpenHom.projectionLinear R (coordinateSystem R S Z) i).toLinearMap
  let P := (Submodule.span R (Set.range (limitBasis R S Z))).map π
  have hm (x : S.X j) : basis R (S.projection i '' Z) (S.map h x) ∈ P := by
    have hr : S.map h x ∈ Set.range (S.projection i) := he ▸ Set.mem_range_self x
    obtain ⟨y, hy⟩ := hr
    rw [← hy]
    exact ⟨limitBasis R S Z y, Submodule.subset_span (Set.mem_range_self y), rfl⟩
  have hv : v.val i ∈ P := by
    rw [← v.property i j h]
    exact pushforward_mem R _ _ (mapsTo_projected S Z h) hm (v.val j)
  exact hv

variable [Nonempty I]

/-- The projections of all points topologically generate the coordinate
limit, for the pointed and unpointed constructions. -/
theorem dense_span_limitBasis :
    Dense (Submodule.span R (Set.range (limitBasis R S Z)) : Set (LimitModule R S Z)) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨v, hv⟩
  obtain ⟨i, V, _, hV, hs⟩ := (coordinateSystem R S Z).exists_projection_preimage_subset
    (fun i j ↦ exists_ge_ge i j) ho hv
  obtain ⟨u, hu, he⟩ := exists_span_same_projection R S Z v i
  refine ⟨u, hs ?_, hu⟩
  change u.val i ∈ V
  rw [he]
  exact hV

/-- Agreement on all generators detects equality of maps into any Hausdorff
target module. -/
theorem limitModule_ext {N : Type*} [AddCommGroup N] [TopologicalSpace N] [Module R N]
    [T2Space N] {f g : LimitModule R S Z →L[R] N}
    (he : ∀ x, f (limitBasis R S Z x) = g (limitBasis R S Z x)) : f = g :=
  ext_of_dense (dense_span_limitBasis R S Z) he

end FreeModule

end CompletedGroupAlgebra
