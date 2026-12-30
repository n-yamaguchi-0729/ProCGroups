/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomDirectSystem

/-!
# Injectivity of the comparison for direct limits of Hom groups

A homomorphism at a compact stage has finite image. If it vanishes on the
limits, its image is killed by a single transition. This treats noninjective
direct systems in Ribes–Zalesskii, Lemma 5.1.4(a).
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

include hs in
/-- If the induced map on the limits vanishes, the stage homomorphism itself
is sent to zero by a sufficiently late transition. -/
theorem diagonalStage_eventually_zero {i : I} (f : CompactOpenHom R (S.X i) (B i))
    (hz : diagonalStage S g i f = 0) :
    ∃ j, ∃ h : i ≤ j, diagonalTransition S g i j h f = 0 := by
  have he (x : B i) (hx : x ∈ Set.range f) : stage g i x = 0 := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := S.surjective_π (fun i j ↦ exists_ge_ge i j) hs i y
    exact DFunLike.congr_fun hz z
  obtain ⟨j, h, hj⟩ := exists_transition_killing g
    (isCompact_range f.continuous).finite_of_discrete he
  exact ⟨j, h, ext fun x ↦ hj (f (S.map h x)) (Set.mem_range_self _)⟩

include hs in
/-- The canonical comparison on the direct limit of Hom is injective. -/
theorem diagonalMap_injective : Function.Injective (diagonalMap S g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using DirectLimit.induction with
  | _ i f =>
    intro hz
    exact (DirectLimit.exists_eq_zero (f := diagonalTransition S g) ⟨i, f⟩).mpr
      (diagonalStage_eventually_zero S g hs f hz)

end CompactOpenHom

end CompletedGroupAlgebra
