/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.FreeQuotients

/-!
# Prescribing the new letters of a finite basis

If a subset of the letters already maps onto a generating family, the
remaining letters may be assigned arbitrarily without losing surjectivity.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {Y E : Type u} [Finite Y]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] [TotallyDisconnectedSpace E]
  {κ : Y → E} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y E κ)

include hι hκ

/-- Extend the assignment from an embedded basis to a surjection between
free pro-C groups while prescribing arbitrary values on the extra letters. -/
theorem exists_surjective_prescribed_extra (e : X ↪ Y)
    (a : ↥((Set.range e)ᶜ) → F) :
    ∃ f : E →ₜ* F, Function.Surjective f ∧ (∀ x, f (κ (e x)) = ι x) ∧
      ∀ z : ↥((Set.range e)ᶜ), f (κ z.val) = a z := by
  classical
  let b : Y → F := fun y ↦ if h : y ∉ Set.range e then a ⟨y, h⟩ else 1
  let c := Function.extend e ι b
  have hgen : TopologicallyGenerates (Set.range c) := by
    apply topologicallyGenerates_mono hι.generates_range
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, e.injective.extend_apply _ _ _⟩
  let v : ConvergingGeneratingMap Y F :=
    ⟨c, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _, hgen⟩
  obtain ⟨f, hf, he⟩ := exists_epimorphism_on_basis hκ hι.hasOpenNormalBasisInClass v
  refine ⟨f, hf, fun x ↦ (he _).trans (e.injective.extend_apply _ _ _), fun z ↦ ?_⟩
  exact (he _).trans ((Function.extend_apply' _ _ _ z.property).trans
    (dite_eq_left z.property))

end ProCGroups.NormalSubgroups
