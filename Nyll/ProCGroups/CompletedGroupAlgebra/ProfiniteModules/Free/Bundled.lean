/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CanonicalExtension

/-!
# Bundled free profinite modules

The canonical construction supplies an object satisfying the existing
`ProfiniteModule.IsFreeOn` predicate. The pointed analogue includes
vanishing at the base point and the pointed extension property.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe u v w

/-- The pointed version of the free profinite module predicate. -/
def ProfiniteModule.IsFreeOnPointed {Λ : ProfiniteRing.{u}} (M : ProfiniteModule.{u, w} Λ)
    (X : Profinite.{v}) (p : X) (ι : X → M) : Prop :=
  Continuous ι ∧ ι p = 0 ∧
    closure (Submodule.span Λ (Set.range ι) : Set M) = Set.univ ∧
      ∀ N : ProfiniteModule.{u, w} Λ, FreeModule.HasLiftTo Λ {p} ι N

namespace FreeModule

variable (Λ : ProfiniteRing.{u}) (X : Profinite.{v})

/-- The bundled free module with a specified subset of vanishing generators. -/
def bundled (Z : Set X) : ProfiniteModule.{u, max u v} Λ where
  toProfinite := Profinite.of (On Λ Z)
  addCommGroup := inferInstanceAs (AddCommGroup (On Λ Z))
  module := inferInstanceAs (Module Λ (On Λ Z))
  isTopologicalAddGroup := inferInstanceAs (IsTopologicalAddGroup (On Λ Z))
  continuousSMul := inferInstanceAs (ContinuousSMul Λ (On Λ Z))

/-- The bundled module on an unpointed space is free. -/
theorem bundled_isFreeOn :
    (bundled Λ X ∅).IsFreeOn X (generator Λ ∅) := by
  refine ⟨continuous_generator Λ ∅, (dense_span_generator Λ ∅).closure_eq, ?_⟩
  intro N
  exact hasLiftTo_empty_iff.mp (hasLiftTo_generator Λ (∅ : Set X) (N := N))

/-- The bundled module on a pointed space is free as a pointed module. -/
theorem bundled_isFreeOnPointed (p : X) :
    (bundled Λ X {p}).IsFreeOnPointed X p (generator Λ {p}) := by
  refine ⟨continuous_generator Λ {p}, generator_zero Λ {p} rfl,
    (dense_span_generator Λ {p}).closure_eq, ?_⟩
  exact fun N ↦ hasLiftTo_generator Λ {p} (N := N)

/-- The extension property for a bundled target in an arbitrary universe. -/
theorem bundled_hasFreeLiftTo (N : ProfiniteModule.{u, w} Λ) :
    (bundled Λ X ∅).HasFreeLiftTo X (generator Λ ∅) N :=
  hasLiftTo_empty_iff.mp (hasLiftTo_generator Λ (∅ : Set X) (N := N))

/-- The pointed extension property for a bundled target in an arbitrary universe. -/
theorem bundled_hasPointedLiftTo (p : X) (N : ProfiniteModule.{u, w} Λ) :
    HasLiftTo Λ {p} (generator Λ {p}) N :=
  hasLiftTo_generator Λ {p}

end FreeModule

end CompletedGroupAlgebra
