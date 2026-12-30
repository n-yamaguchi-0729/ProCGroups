/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomDirectLimitKernel

/-!
# Surjectivity of the comparison for direct limits of Hom groups

Use finite-stage factorization on the source and the linear lifting of a
finite image on the target. Passing to a common later stage gives the
diagonal factorization of Ribes–Zalesskii, Lemma 5.1.4(a).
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

include hs in
/-- A continuous homomorphism between the two limits is induced by a single
homomorphism at a common stage of both systems. -/
theorem exists_diagonalStage (f : CompactOpenHom R S.inverseLimit (DirectLimit B g)) :
    ∃ i, ∃ u : CompactOpenHom R (S.X i) (B i), diagonalStage S g i u = f := by
  let C := LinearMap.range f.toMap.toLinearMap
  have : Finite C := (isCompact_range f.continuous).finite_of_discrete
  obtain ⟨i, u, hu⟩ := exists_finite_stage_factor (N := C) S hs f.toMap.rangeRestrict
  obtain ⟨j, hj⟩ := exists_eventual_embedding g C
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  obtain ⟨t, _, ht⟩ := hj k hjk
  let v : C →L[R] B k := ⟨t, continuous_of_discreteTopology⟩
  let w := v.comp (u.comp (transitionLinear R S hik))
  refine ⟨k, ofMap w, ext fun x ↦ ?_⟩
  change stage g k (t (u (S.map hik (S.projection k x)))) = f x
  rw [S.projection_compatible, ht, hu]
  rfl

include hs in
/-- The canonical comparison on the direct limit of Hom is surjective. -/
theorem diagonalMap_surjective : Function.Surjective (diagonalMap S g) := by
  intro f
  obtain ⟨i, u, hu⟩ := exists_diagonalStage S g hs f
  exact ⟨⟦⟨i, u⟩⟧, hu⟩

/-- The direct limit of the compact-open Hom groups is the group of all
continuous homomorphisms between the limits, over a fixed compact ring. -/
def diagonalEquiv :
    DirectLimit (fun i ↦ CompactOpenHom R (S.X i) (B i)) (diagonalTransition S g) ≃+
      CompactOpenHom R S.inverseLimit (DirectLimit B g) :=
  AddEquiv.ofBijective (diagonalMap S g)
    ⟨diagonalMap_injective S g hs, diagonalMap_surjective S g hs⟩

/-- The comparison equivalence acts by composition with the two structure maps. -/
theorem diagonalEquiv_apply (i : I) (f : CompactOpenHom R (S.X i) (B i)) (x : S.inverseLimit) :
    diagonalEquiv S g hs ⟦⟨i, f⟩⟧ x = stage g i (f (S.projection i x)) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
