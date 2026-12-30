/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.EpimorphismClasses

/-!
# Strong and weak lifting properties

Ribes–Zalesskii, Definition 3.5.1. In both tests the given map from
the group to the base of the extension is required to be surjective.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

/-- All prescribed epimorphisms have a continuous lift along `α`,
without requiring the lift to be onto. -/
def HasWeakLifts (G : Type u) [Group G] [TopologicalSpace G]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (α : A →ₜ* B) : Prop :=
  ∀ φ : G →ₜ* B, Function.Surjective φ → ∃ ψ : G →ₜ* A, α.comp ψ = φ

/-- Every embedding problem with cover in `E` has a weak solution. -/
def HasWeakLiftingProperty (G : Type u) [Group G] [TopologicalSpace G]
    (E : EpimorphismClass.{u}) : Prop :=
  ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B), Function.Surjective α → E.Mem α → HasWeakLifts G α

/-- The strong lifting property over `E` for a profinite group. For a
finite group the strict weight bound makes the property vacuous. -/
def HasStrongLiftingProperty (G : Type u) [Group G] [TopologicalSpace G]
    (E : EpimorphismClass.{u}) : Prop :=
  ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B), Function.Surjective α → E.Mem α →
    localWeight B < localWeight G → localWeight A ≤ localWeight G → HasProperLifts G α

variable {G : Type u} [Group G] [TopologicalSpace G] {E : EpimorphismClass.{u}}

/-- The weak lifting test restricts to finite kernels. -/
theorem HasWeakLiftingProperty.finiteKernel (h : HasWeakLiftingProperty G E) :
    HasWeakLiftingProperty G E.finiteKernel := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
  exact h α hα he.1

/-- The weak test with finite kernels includes the finite abelian
minimal normal test. -/
theorem HasWeakLiftingProperty.abelianChief (h : HasWeakLiftingProperty G E.finiteKernel) :
    HasWeakLiftingProperty G E.abelianChief := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
  exact h α hα he.1.1

/-- The strong test restricts to finite minimal normal kernels. -/
theorem HasStrongLiftingProperty.chief (h : HasStrongLiftingProperty G E) :
    HasStrongLiftingProperty G E.chief := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he
  exact h α hα he.1.1

end ProCGroups.FreeProC.Characterization
