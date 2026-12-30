/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.FiniteModuleStageLift
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.LinearFiniteStageFactorization

/-!
# The direct system of diagonal Hom groups

A transition in the source goes backwards and a transition in the target
goes forwards, inducing a direct system of homomorphisms at matching indices.
We construct the natural map to the Hom group of the two limits.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

open ModuleDirectLimit

variable {R I : Type*} [Ring R] [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module R (S.X i)] [IsModuleSystem R S]
  {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
  [∀ i, IsTopologicalAddGroup (B i)]
  (g : ∀ i j : I, i ≤ j → B i →ₗ[R] B j) [DirectedSystem B (g · · ·)]

/-- The direct transition on stage homomorphisms. -/
def diagonalTransition (i j : I) (h : i ≤ j) :
    CompactOpenHom R (S.X i) (B i) →+ CompactOpenHom R (S.X j) (B j) :=
  ((postcomp (S.X j) (⟨g i j h, continuous_of_discreteTopology⟩ : B i →L[R] B j)).comp
    (precomp (B i) (transitionLinear R S h))).toAddMonoidHom

instance : DirectedSystem (fun i ↦ CompactOpenHom R (S.X i) (B i))
    (diagonalTransition S g · · ·) where
  map_self {i} f := ext fun x ↦ (DirectedSystem.map_self' g (f (S.map le_rfl x))).trans
    (congrArg f (S.map_id_apply i x))
  map_map {k _ i} h l f := ext fun x ↦
    (DirectedSystem.map_map' g h l (f (S.map h (S.map l x)))).trans
      (congrArg (g i k (h.trans l)) (congrArg f (S.map_comp_apply h l x)))

variable [IsDirectedOrder I] [Nonempty I] [TopologicalSpace (DirectLimit B g)]
  [IsTopologicalAddGroup (DirectLimit B g)]

/-- Map a stage homomorphism to the Hom of the limits by composing with
the canonical projection and the canonical map into the direct limit. -/
def diagonalStage (i : I) : CompactOpenHom R (S.X i) (B i) →+
    CompactOpenHom R S.inverseLimit (DirectLimit B g) :=
  ((postcomp S.inverseLimit
    (⟨stage g i, continuous_of_discreteTopology⟩ : B i →L[R] DirectLimit B g)).comp
    (precomp (B i) (projectionLinear R S i))).toAddMonoidHom

/-- The stage maps commute with transitions. -/
theorem diagonalStage_transition (i j : I) (h : i ≤ j) (f : CompactOpenHom R (S.X i) (B i)) :
    diagonalStage S g i f = diagonalStage S g j (diagonalTransition S g i j h f) := by
  apply ext
  intro x
  change stage g i (f (S.projection i x)) = stage g j (g i j h (f (S.map h (S.projection j x))))
  rw [S.projection_compatible, stage_transition]

/-- The canonical map from the direct limit of Hom to the Hom of the
inverse and direct limits. -/
def diagonalMap :
    DirectLimit (fun i ↦ CompactOpenHom R (S.X i) (B i)) (diagonalTransition S g) →+
      CompactOpenHom R S.inverseLimit (DirectLimit B g) where
  toFun := DirectLimit.lift (diagonalTransition S g) (fun i ↦ diagonalStage S g i)
    (diagonalStage_transition S g)
  map_zero' := DirectLimit.lift_zero (fun i ↦ diagonalStage S g i) (diagonalStage_transition S g)
  map_add' := DirectLimit.lift_add (fun i ↦ diagonalStage S g i) (diagonalStage_transition S g)

/-- Formula on a homomorphism represented at one stage. -/
theorem diagonalMap_apply (i : I) (f : CompactOpenHom R (S.X i) (B i)) (x : S.inverseLimit) :
    diagonalMap S g ⟦⟨i, f⟩⟧ x = stage g i (f (S.projection i x)) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
