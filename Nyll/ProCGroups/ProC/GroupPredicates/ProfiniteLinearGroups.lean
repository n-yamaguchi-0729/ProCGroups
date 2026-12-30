/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Matrix groups over profinite rings

Ribes–Zalesskii, Example 2.1.6(3). The unit group of a compact
Hausdorff topological monoid inherits the topology from its underlying
space. For a profinite commutative ring this yields the profinite
unit group and the general and special linear groups.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

/-- A matrix space is a product of copies of the entry space. -/
scoped instance compactSpace_matrix {m n R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (Matrix m n R) :=
  inferInstanceAs (CompactSpace (m → n → R))

/-- Total disconnectedness also passes to the matrix space. -/
scoped instance totallyDisconnectedSpace_matrix {m n R : Type*} [TopologicalSpace R]
    [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Matrix m n R) :=
  inferInstanceAs (TotallyDisconnectedSpace (m → n → R))

/-- Total disconnectedness of the ambient monoid suffices for its units. -/
scoped instance totallyDisconnectedSpace_units {M : Type*} [Monoid M] [TopologicalSpace M]
    [TotallyDisconnectedSpace M] : TotallyDisconnectedSpace Mˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The topology on the units equals the subspace topology in the compact
Hausdorff case, even for a noncommutative monoid. -/
theorem isClosedEmbedding_units_val (M : Type*) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [CompactSpace M] [T2Space M] :
    Topology.IsClosedEmbedding (Units.val : Mˣ → M) :=
  Units.continuous_val.isClosedEmbedding Units.val_injective

variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

/-- The determinant-one condition defines a closed subgroup of GL. -/
scoped instance compactSpace_specialLinear : CompactSpace (SpecialLinearGroup n R) :=
  SpecialLinearGroup.isClosedEmbedding_toGL.compactSpace

variable [TotallyDisconnectedSpace R]

/-- Total disconnectedness follows from the natural embedding of SL into GL. -/
scoped instance totallyDisconnectedSpace_specialLinear :
    TotallyDisconnectedSpace (SpecialLinearGroup n R) :=
  ⟨SpecialLinearGroup.isEmbedding_toGL.isTotallyDisconnected
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The group of invertible elements of a profinite commutative ring. -/
def profiniteUnits : ProfiniteGrp := ProfiniteGrp.of Rˣ

/-- The profinite general linear group over R. -/
def profiniteGL : ProfiniteGrp := ProfiniteGrp.of (GL n R)

/-- The profinite special linear group over R. -/
def profiniteSL : ProfiniteGrp := ProfiniteGrp.of (SpecialLinearGroup n R)

end ProCGroups.GeneralLinear
