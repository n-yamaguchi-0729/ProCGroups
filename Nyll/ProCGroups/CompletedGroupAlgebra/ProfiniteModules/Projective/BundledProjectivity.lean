/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.FreeProjectivity

/-!
# Projectivity for the bundled freeness predicates

We recover projectivity starting with a bundled free profinite module,
including the pointed version.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ProfiniteModule

universe u v w z

variable {Λ : ProfiniteRing.{u}} {M : ProfiniteModule.{u, w} Λ}
  {X : Profinite.{v}} {ι : X → M}

/-- Bundle a profinite module for use in the lifting property. -/
def ofTopological (Λ : ProfiniteRing.{u}) (A : Type w) [AddCommGroup A] [Module Λ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul Λ A] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] : ProfiniteModule.{u, w} Λ where
  toProfinite := Profinite.of A
  addCommGroup := inferInstanceAs (AddCommGroup A)
  module := inferInstanceAs (Module Λ A)
  isTopologicalAddGroup := inferInstanceAs (IsTopologicalAddGroup A)
  continuousSMul := inferInstanceAs (ContinuousSMul Λ A)

/-- The underlying module of a bundled free module is free. -/
theorem IsFreeOn.profiniteFree (h : M.IsFreeOn X ι) : ProfiniteFree.{v, w} Λ M := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, ∅,
    Set.subsingleton_empty, ι, h.1, fun _ hx ↦ False.elim hx, ?_⟩
  intro A _ _ _ _ _ _ _ _
  exact FreeModule.hasLiftTo_empty_iff.mpr (h.2.2 (ofTopological Λ A))

/-- The underlying module of a bundled pointed free module is free. -/
theorem IsFreeOnPointed.profiniteFree {p : X} (h : M.IsFreeOnPointed X p ι) :
    ProfiniteFree.{v, w} Λ M := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, {p},
    Set.subsingleton_singleton, ι, h.1, fun _ hx ↦ (congrArg ι hx).trans h.2.1, ?_⟩
  intro A _ _ _ _ _ _ _ _
  exact h.2.2.2 (ofTopological Λ A)

/-- A bundled free module on a profinite space is projective. -/
theorem IsFreeOn.projective (h : M.IsFreeOn X ι) : ProfiniteProjective.{z} Λ M :=
  h.profiniteFree.projective

/-- A bundled free module on a pointed profinite space is projective. -/
theorem IsFreeOnPointed.projective {p : X} (h : M.IsFreeOnPointed X p ι) :
    ProfiniteProjective.{z} Λ M :=
  h.profiniteFree.projective

end ProfiniteModule

end CompletedGroupAlgebra
