/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomDirectLimitRange

/-!
# The topological comparison for direct limits of Hom groups

Under the compact-open topologies the comparison and its inverse are
continuous. Here both Hom groups have discrete topology, with the direct
limit on the left taken in discrete groups.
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

variable [IsDirectedOrder I] [Nonempty I] [TopologicalSpace (DirectLimit B g)]
  [IsTopologicalAddGroup (DirectLimit B g)]

variable [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
  (hs : ∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h))

variable [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [TopologicalSpace R] [CompactSpace R] [∀ i, ContinuousSMul R (B i)]
  [DiscreteTopology (DirectLimit B g)]

variable [TopologicalSpace
    (DirectLimit (fun i ↦ CompactOpenHom R (S.X i) (B i)) (diagonalTransition S g))]
  [DiscreteTopology
    (DirectLimit (fun i ↦ CompactOpenHom R (S.X i) (B i)) (diagonalTransition S g))]

/-- The topological comparison of Ribes–Zalesskii, Lemma 5.1.4(a) over a
fixed compact coefficient ring. -/
def diagonalTopologicalEquiv :
    DirectLimit (fun i ↦ CompactOpenHom R (S.X i) (B i)) (diagonalTransition S g) ≃ₜ+
      CompactOpenHom R S.inverseLimit (DirectLimit B g) where
  __ := diagonalEquiv S g hs
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- On each representative the comparison is the prescribed natural map. -/
theorem diagonalTopologicalEquiv_apply (i : I) (f : CompactOpenHom R (S.X i) (B i))
    (x : S.inverseLimit) :
    diagonalTopologicalEquiv S g hs ⟦⟨i, f⟩⟧ x = stage g i (f (S.projection i x)) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
