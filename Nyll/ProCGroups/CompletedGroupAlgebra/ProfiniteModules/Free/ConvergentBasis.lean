/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CanonicalExtension
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.Generators
public import Mathlib.Topology.AlexandrovDiscrete

/-!
# Free profinite modules on sets converging to zero

The one-point compactification of a discrete set turns the pointed
extension property into the extension property for functions converging
to zero along the cofinite filter. This is the characterization of
Ribes–Zalesskii, Lemma 5.2.5(b).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

/-- The unique extension property for maps from an arbitrary set that
converge to zero along the cofinite filter. -/
def HasConvergentLiftTo (R : Type*) [Ring R] {S M : Type*} [AddCommGroup M] [Module R M]
    [TopologicalSpace M] (ι : S → M) (N : Type*) [AddCommGroup N] [Module R N]
    [TopologicalSpace N] : Prop :=
  ∀ f : S → N, MapConvergesToZero f → ∃! F : M →L[R] N, ∀ s, F (ι s) = f s

variable {R S : Type*} [Ring R]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

variable [TopologicalSpace S] [DiscreteTopology S] {ι : OnePoint S → M}

/-- Restriction to the discrete subset converts a pointed universal property
to the convergent universal property, and conversely. -/
theorem hasLiftTo_onePoint_iff (hz : ι OnePoint.infty = 0) :
    HasLiftTo R {OnePoint.infty} ι N ↔ HasConvergentLiftTo R (fun s : S ↦ ι s) N := by
  rw [hasLiftTo_singleton_iff]
  constructor
  · intro h f hf
    let g : OnePoint S → N := fun x ↦ x.elim 0 f
    have hg : Continuous g := continuous_onePoint_zero_extension_iff_mapConvergesToZero.mpr hf
    obtain ⟨F, hF, hu⟩ := h g hg rfl
    refine ⟨F, fun s ↦ hF s, fun G hG ↦ hu G ?_⟩
    intro x
    cases x with
    | infty => rw [hz, map_zero]; rfl
    | coe s => exact hG s
  · intro h f hf hp
    have hf' : MapConvergesToZero (fun s : S ↦ f s) := by
      rw [OnePoint.continuous_iff_from_discrete, hp] at hf
      exact hf
    obtain ⟨F, hF, hu⟩ := h (fun s : S ↦ f s) hf'
    refine ⟨F, ?_, fun G hG ↦ hu G (fun s ↦ hG s)⟩
    intro x
    cases x with
    | infty => rw [hz, hp, map_zero]
    | coe s => exact hF s

/-- The generator map on the discrete subset converges to zero. -/
theorem mapConvergesToZero_restrict (hi : Continuous ι) (hz : ι OnePoint.infty = 0) :
    MapConvergesToZero (fun s : S ↦ ι s) := by
  rw [OnePoint.continuous_iff_from_discrete, hz] at hi
  exact hi

variable (R S) [TopologicalSpace R] [IsTopologicalRing R]

/-- The pointed free module on the one-point compactification. -/
abbrev Convergent := On R ({OnePoint.infty} : Set (OnePoint S))

/-- The canonical family of generators, indexed by the discrete set. -/
def convergentBasis (s : S) : Convergent R S := generator R {OnePoint.infty} (s : OnePoint S)

/-- The canonical family converges to zero along the cofinite filter. -/
theorem convergentBasis_converges : MapConvergesToZero (convergentBasis R S) :=
  mapConvergesToZero_restrict (continuous_generator R _) (generator_zero R _ rfl)

variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- The free profinite module on the set has the convergent universal property. -/
theorem hasConvergentLiftTo_basis [CompactSpace R] :
    HasConvergentLiftTo R (convergentBasis R S) N :=
  (hasLiftTo_onePoint_iff (generator_zero R {OnePoint.infty} rfl)).mp
    (hasLiftTo_generator R _)

end FreeModule

end CompletedGroupAlgebra
