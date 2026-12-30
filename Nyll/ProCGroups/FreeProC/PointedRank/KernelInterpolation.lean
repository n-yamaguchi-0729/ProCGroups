/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.DisjointPairs
public import Nyll.ProCGroups.FreeProC.RankCriteria.KernelGenerators
public import Nyll.ProCGroups.ProC.Quotients.EpimorphismSections

/-!
# Lifting a continuous pointed generating map over a finite kernel
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Generation ProC

universe u

variable {X : Type u} [TopologicalSpace X] [T1Space X] [ZeroDimensionalSpace X]
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]

/-- On each pair of letters with common image, choose lifts differing by
a prescribed element of the finite kernel. Interpolating these choices
produces a continuous lift which generates the full covering group. -/
theorem exists_generating_lift_of_collisions (α : A →ₜ* B) (hα : Function.Surjective α)
    [Finite α.toMonoidHom.ker] {x₀ : X} (f : X → B) (hf : Continuous f)
    (hb : f x₀ = 1) (hg : TopologicallyGenerates (Set.range f))
    (h : ∀ s : Set X, s.Finite → ∃ x ∉ s, ∃ y ∉ s, x ≠ y ∧ f x = f y) :
    ∃ ξ : X → A, Continuous ξ ∧ ξ x₀ = 1 ∧ TopologicallyGenerates (Set.range ξ) ∧
      ∀ x, α (ξ x) = f x := by
  obtain ⟨e, he, hfe⟩ :=
    exists_disjoint_pairs h (Set.finite_singleton x₀) α.toMonoidHom.ker
  obtain ⟨δ, hc, _, hd, ht⟩ := exists_pointed_interpolation x₀ e he
    (fun p ↦ if p.2 then 1 else p.1)
  obtain ⟨s, hs, hr, h1⟩ := exists_continuousSection_of_surjective α hα
  let ξ := fun x ↦ (δ x).val * s (f x)
  have hp (x) : α (ξ x) = f x := by
    rw [show ξ x = _ * _ from rfl, map_mul, show α (δ x).val = 1 from (δ x).property, one_mul]
    exact hr _
  refine ⟨ξ, (continuous_subtypeVal.comp hc).mul (hs.comp hf), ?_, ?_, hp⟩
  · unfold ξ
    rw [hd, hb, h1, mul_one]
    rfl
  apply topologicallyGenerates_of_ker_le α
  · rwa [show α ∘ ξ = f from funext hp]
  intro a ha
  let k : α.toMonoidHom.ker := ⟨a, ha⟩
  have heq : ξ (e (k, false)) / ξ (e (k, true)) = a := by
    unfold ξ
    rw [ht, ht, hfe]
    change a * _ / (1 * _) = a
    rw [one_mul, mul_div_cancel_right]
  rw [← heq]
  apply Subgroup.div_mem
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, rfl⟩)
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, rfl⟩)

end ProCGroups.FreeProC
