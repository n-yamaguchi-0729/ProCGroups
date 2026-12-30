/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.TargetLimits
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.OpenSubmoduleLimit

/-!
# Testing freeness on finite targets

A profinite target is recovered from its finite discrete quotients.
Consequently testing the extension property on these quotients suffices
(Ribes–Zalesskii, §5.2).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

universe v

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {Z : Set X} {ι : X → M}
variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
variable {N : Type v} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- Testing the extension property on all open submodule quotients suffices. -/
theorem hasLiftTo_of_open_quotients
    (h : ∀ P : Submodule R N, IsOpen (P : Set N) → HasLiftTo R Z ι (N ⧸ P)) :
    HasLiftTo R Z ι N :=
  (hasLiftTo_inverseLimit (openSubmoduleSystem R N)
    (fun i ↦ h (openSubmoduleFamily R N i) (OrderDual.ofDual i).property)).of_equiv
      (openSubmoduleLimitEquiv R N).symm

/-- It is sufficient to test the extension property on finite discrete modules
in the universe of the target. -/
theorem hasLiftTo_of_finite
    (h : ∀ (D : Type v) [AddCommGroup D] [Module R D] [TopologicalSpace D]
      [IsTopologicalAddGroup D] [ContinuousSMul R D] [Finite D] [DiscreteTopology D],
      HasLiftTo R Z ι D) : HasLiftTo R Z ι N := by
  apply hasLiftTo_of_open_quotients
  intro P hp
  have : Finite (N ⧸ P) := AddSubgroup.quotient_finite_of_isOpen P.toAddSubgroup hp
  have : DiscreteTopology (N ⧸ P) := QuotientAddGroup.discreteTopology (N := P.toAddSubgroup) hp
  exact h (N ⧸ P)

/-- The empty vanishing set gives the existing bundled universal property. -/
theorem hasLiftTo_empty_iff_bundled {Λ : ProfiniteRing} {F : ProfiniteModule Λ}
    {ι : X → F} {D : ProfiniteModule Λ} :
    HasLiftTo Λ (∅ : Set X) ι D ↔ ProfiniteModule.HasFreeLiftTo F X ι D :=
  hasLiftTo_empty_iff

end FreeModule

end CompletedGroupAlgebra
