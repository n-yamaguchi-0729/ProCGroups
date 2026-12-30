/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.KernelGenerators
public import Nyll.ProCGroups.ProC.Quotients.EpimorphismSections

/-!
# Inserting kernel generators in the fiber over one
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Generation ProC

universe u

variable {X Y : Type u}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

omit [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B] in
/-- A continuous pointed section multiplied by a family converging
to one gives another such family. -/
theorem converges_mul_section [NonarchimedeanGroup B] {f : X → B} {a : X → A}
    (hf : FamilyConvergesToOneAlongOpenSubgroups f)
    (ha : FamilyConvergesToOneAlongOpenSubgroups a)
    {s : B → A} (hs : Continuous s) (hb : s 1 = 1) :
    FamilyConvergesToOneAlongOpenSubgroups (fun x ↦ a x * s (f x)) := by
  have hc : FamilyConvergesToOne (s ∘ f) := by
    have ht := hs.continuousAt (x := 1)
    rw [ContinuousAt, hb] at ht
    exact ht.comp hf.to_familyConvergesToOne
  intro U
  refine ((ha U).union (hc.to_alongOpenSubgroups U)).subset ?_
  intro x hx
  by_cases h : a x ∈ U
  · exact Or.inr fun hy ↦ hx (U.mul_mem h hy)
  · exact Or.inl h

/-- Put a prescribed generating family of the kernel on an injection
into the fiber over one, and use a normalized section elsewhere.
The resulting lift generates the entire source. -/
theorem exists_generating_section_lift (α : A →ₜ* B) (hα : Function.Surjective α)
    (f : X → B) (hf : FamilyConvergesToOneAlongOpenSubgroups f)
    (hg : TopologicallyGenerates (Set.range f))
    (a : ConvergingGeneratingMap Y α.toMonoidHom.ker)
    (e : Y ↪ X) (he : ∀ y, f (e y) = 1) :
    ∃ ξ : X → A, FamilyConvergesToOneAlongOpenSubgroups ξ ∧
      TopologicallyGenerates (Set.range ξ) ∧ (∀ x, α (ξ x) = f x) ∧
      (∀ y, ξ (e y) = (a y).val) ∧ (∀ x, f x = 1 → x ∉ Set.range e → ξ x = 1) := by
  obtain ⟨s, hs, hr, hb⟩ := exists_continuousSection_of_surjective α hα
  let b := Function.extend e a 1
  let ξ := fun x ↦ (b x).val * s (f x)
  have hp (x) : α (ξ x) = f x := by
    rw [show ξ x = _ * _ from rfl, map_mul, show α (b x).val = 1 from (b x).property, one_mul]
    exact hr _
  have hx (y) : ξ (e y) = (a y).val := by
    unfold ξ b
    rw [e.injective.extend_apply, he, hb, mul_one]
  refine ⟨ξ, ?_, ?_, hp, hx, ?_⟩
  · have : NonarchimedeanGroup B := Duality.nonarchimedean_of_profinite
    exact converges_mul_section hf ((a.convergesToOneAlongOpenSubgroups.extend_one e).comp
      (ContinuousMonoidHom.subtype α.toMonoidHom.ker)) hs hb
  · apply topologicallyGenerates_of_ker_le α
    · rwa [show α ∘ ξ = f from funext hp]
    · apply le_closedSubgroupGenerated_of_generators a.generates
      intro y
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨e y, hx y⟩)
  · intro x h1 hne
    unfold ξ b
    rw [Function.extend_apply' _ _ _ hne, h1, hb, mul_one]
    rfl

end ProCGroups.FreeProC
