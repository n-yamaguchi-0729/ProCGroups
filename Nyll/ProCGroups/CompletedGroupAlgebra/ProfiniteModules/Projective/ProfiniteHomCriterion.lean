/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.HomExactness

/-!
# Characterizing profinite projectives by exactness

Either of the two categories suffices for testing exactness of Hom from a
profinite module. Both converses use the finite criterion on the short
exact sequence formed with the kernel.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open CompactOpenHom

universe v w

variable {R M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [CompactSpace R] [CompactSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M] [ContinuousSMul R M]

/-- Projectivity is equivalent to exactness of Hom from the module on
short exact sequences of profinite modules. -/
theorem profiniteProjective_iff_hom_profinite_exact :
    ProfiniteProjective.{v} R M ↔
    ∀ (A B C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
      [IsTopologicalAddGroup C] [ContinuousSMul R A] [ContinuousSMul R B] [ContinuousSMul R C]
      [CompactSpace A] [CompactSpace B] [CompactSpace C] [T2Space A] [T2Space B] [T2Space C]
      [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace C]
      (i : C →L[R] B) (p : B →L[R] A), Function.Injective i → Function.Exact i p →
        Function.Surjective p → PostExact M i p := by
  constructor
  · intro h A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i p hi he hp
    exact h.hom_profinite_exact hi he hp
  · intro h
    apply (profiniteProjective_iff_finiteLifting.{w, v}).mpr
    intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    apply lifting_of_postExact
    intro p hp
    exact h A B (LinearMap.ker p.toLinearMap) _ p Subtype.val_injective
      (LinearMap.exact_subtype_ker_map p.toLinearMap) hp

/-- Projectivity is equivalent to exactness of Hom from the module on
short exact sequences of discrete modules. -/
theorem profiniteProjective_iff_hom_discrete_exact :
    ProfiniteProjective.{v} R M ↔
    ∀ (A B C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
      [IsTopologicalAddGroup C] [ContinuousSMul R A] [ContinuousSMul R B] [ContinuousSMul R C]
      [DiscreteTopology A] [DiscreteTopology B] [DiscreteTopology C]
      (i : C →L[R] B) (p : B →L[R] A), Function.Injective i → Function.Exact i p →
        Function.Surjective p → PostExact M i p := by
  constructor
  · intro h A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i p hi he hp
    exact h.hom_discrete_exact hi he hp
  · intro h
    apply (profiniteProjective_iff_finiteLifting.{w, v}).mpr
    intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    apply lifting_of_postExact
    intro p hp
    exact h A B (LinearMap.ker p.toLinearMap) _ p Subtype.val_injective
      (LinearMap.exact_subtype_ker_map p.toLinearMap) hp

end CompletedGroupAlgebra
