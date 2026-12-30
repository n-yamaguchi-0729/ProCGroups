/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Nyll.ProCGroups.FreeProC.InvariantBases.DisjointMotions

/-!
# Linear dependence in orbits of locally constant functions
-/

@[expose] public section

namespace ProCGroups.FreeProC

universe u v

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Infinite X]
    {K : Type v} [Field K] [TopologicalSpace K] [DiscreteTopology K]

/-- A nonconstant continuous function belongs to the linear span of
its translates distinct from itself. This is the stronger assertion
used in the proof of Ribes–Zalesskii, Theorem 3.5.13. -/
theorem mem_span_other_translates (f : C(X, K)) {x y : X} (hxy : f x ≠ f y) :
    f ∈ Submodule.span K
      (Set.range (fun e : X ≃ₜ X ↦ f.comp e.toContinuousMap) \ {f}) := by
  obtain ⟨e, d, he, hd, hed, ht⟩ := exists_disjoint_motions f.continuous hxy
  let g (e : X ≃ₜ X) := f.comp e.toContinuousMap
  let V := Submodule.span K (Set.range g \ {f})
  have hg (a : X ≃ₜ X) (ha : f ∘ a ≠ f) : g a ∈ V :=
    Submodule.subset_span ⟨Set.mem_range_self _, fun h ↦
      ha (funext fun z ↦ DFunLike.congr_fun (show g a = f from h) z)⟩
  have hr : g e + g d - g (d.trans e) = f := by
    apply ContinuousMap.ext
    intro z
    change f (e z) + f (d z) - f (e (d z)) = f z
    rcases ht z with hz | ⟨hz, hz'⟩
    · rw [hz, add_sub_cancel_left]
    · rw [hz, hz', add_sub_cancel_right]
  have hm := V.sub_mem (V.add_mem (hg e he) (hg d hd)) (hg _ hed)
  rw [hr] at hm
  exact hm

/-- The whole homeomorphism orbit of a nonconstant function is
linearly dependent, even after repetitions are removed. -/
theorem not_linearIndepOn_translates (f : C(X, K)) {x y : X} (hxy : f x ≠ f y) :
    ¬ LinearIndepOn K id (Set.range fun e : X ≃ₜ X ↦ f.comp e.toContinuousMap) := by
  intro h
  have hm : f ∈ Set.range (fun e : X ≃ₜ X ↦ f.comp e.toContinuousMap) :=
    ⟨Homeomorph.refl X, rfl⟩
  apply h.notMem_span hm
  rw [Set.image_id]
  exact mem_span_other_translates f hxy

end ProCGroups.FreeProC
