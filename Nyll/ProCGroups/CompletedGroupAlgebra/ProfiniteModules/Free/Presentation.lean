/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CoordinateExtension

/-!
# Transporting the free module construction along a presentation

For each identification of the generating space with an inverse limit of
finite spaces, the corresponding limit of coordinate modules is free on the
original generating space. This includes the case of an arbitrary chosen
base point.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

section Transport

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable {Z : Set X} {ι : X → M}
variable {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {κ : Y → M}

/-- Transport generators by a homeomorphism in the source. -/
theorem HasLiftTo.reindex (h : HasLiftTo R (e '' Z) κ N) :
    HasLiftTo R Z (κ ∘ e) N := by
  intro f hf hz
  have hzero : ∀ y ∈ e '' Z, (f ∘ e.symm) y = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, e.symm_apply_apply, hz x hx]
  obtain ⟨F, hF, hu⟩ := h (f ∘ e.symm) (hf.comp e.symm.continuous) hzero
  refine ⟨F, fun x ↦ ?_, fun G hG ↦ hu G fun y ↦ ?_⟩
  · rw [Function.comp_apply, hF, Function.comp_apply, e.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [Function.comp_apply, e.symm_apply_apply]
    exact hG x

end Transport

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {I : Type*} [Preorder I] (S : InverseSystem (I := I)) [∀ i, Finite (S.X i)]
variable {X : Type*} [TopologicalSpace X] (Z : Set X) (e : X ≃ₜ S.inverseLimit)

/-- The generator map for a presentation of a space as an inverse limit. -/
def presentedBasis : X → LimitModule R S (e '' Z) := limitBasis R S (e '' Z) ∘ e

/-- Projected generators vanish on the specified subset. -/
theorem presentedBasis_zero {x : X} (hx : x ∈ Z) : presentedBasis R S Z e x = 0 :=
  limitBasis_zero R S _ (Set.mem_image_of_mem e hx)

variable [∀ i, DiscreteTopology (S.X i)]

/-- Continuity of the generator map for a presentation. -/
theorem continuous_presentedBasis : Continuous (presentedBasis R S Z e) :=
  (continuous_limitBasis R S (e '' Z)).comp e.continuous

variable [Nonempty I] [IsDirectedOrder I]

/-- The generators of a presentation topologically span the coordinate limit. -/
theorem dense_span_presentedBasis :
    Dense (Submodule.span R (Set.range (presentedBasis R S Z e)) :
      Set (LimitModule R S (e '' Z))) := by
  rw [presentedBasis, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact dense_span_limitBasis R S _

variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- Any finite presentation gives the free profinite module of a space with
a vanishing set (Ribes–Zalesskii, Proposition 5.2.2). -/
theorem hasLiftTo_presentedBasis [CompactSpace R] :
    HasLiftTo R Z (presentedBasis R S Z e) N :=
  (hasLiftTo_limitBasis R S (e '' Z)).reindex e

end FreeModule

end CompletedGroupAlgebra
