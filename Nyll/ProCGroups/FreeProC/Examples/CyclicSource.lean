/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.InfiniteCyclic
public import Nyll.ProCGroups.FreeProC.Basic

/-!
# The infinite cyclic group and the free group of rank one
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass FreeProC Generation ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : Multiplicative ℤ →ₜ* F}

/-- A completion of the infinite cyclic group is free on the image
of its positive generator, even for the unrestricted mapping property. -/
theorem IsProCCompletion.isFree_on_generator
    (hι : IsProCCompletion C (Multiplicative ℤ) F ι)
    (X : Type u) [TopologicalSpace X] [Unique X] :
    IsFreeProCGroup (C := C) (fun _ : X ↦ ι (Multiplicative.ofAdd 1)) := by
  refine ⟨hι.hasOpenNormalBasisInClass, continuous_const, ?_, ?_⟩
  · rw [Set.range_const]
    exact topologicallyGenerates_singleton_of_denseRange_mint ι.toMonoidHom hι.denseRange
  · intro G _ _ _ _ _ _ hG φ _
    obtain ⟨f, hf, hu⟩ := hι.existsUnique_of_generator hG (φ default)
    refine ⟨f.toMonoidHom, ⟨f.continuous, fun x ↦ hf.trans
      (congrArg φ (Subsingleton.elim default x))⟩, ?_⟩
    rintro g ⟨hg, h⟩
    exact congrArg ContinuousMonoidHom.toMonoidHom (hu ⟨g, hg⟩ (h default))

/-- A rank-one free generator with the unrestricted mapping property
characterizes completion of the infinite cyclic group. -/
theorem isProCCompletion_iff_free_on_generator (X : Type u)
    [TopologicalSpace X] [Unique X] :
    IsProCCompletion C (Multiplicative ℤ) F ι ↔
      IsFreeProCGroup (C := C) (fun _ : X ↦ ι (Multiplicative.ofAdd 1)) := by
  refine ⟨fun h ↦ h.isFree_on_generator X, ?_⟩
  intro h
  apply isProCCompletion_of_generator h.hasOpenNormalBasisInClass
  · have hg := h.generates_range
    rw [Set.range_const, topologicallyGenerates_iff_dense, ← Subgroup.zpowers_eq_closure] at hg
    apply hg.mono
    intro y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨Multiplicative.ofAdd n, MonoidHom.apply_mint F ι.toMonoidHom _⟩
  · intro G _ _ _ _ _ _ hG g
    exact ⟨h.liftHom hG (fun _ ↦ g) continuous_const,
      h.liftHom_apply hG (fun _ ↦ g) continuous_const default⟩

end ProCGroups.Completion

namespace ProCGroups.FreeProC

universe u

/-- A finite discrete free generating space gives a free converging
family on the same set. -/
theorem IsFreeProCGroup.converging_of_finite
    {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    [Finite X] [DiscreteTopology X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsFreeProCGroup (C := C) ι) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι :=
  ⟨hι.hasOpenNormalBasisInClass, .of_finite_domain ι, hι.generates_range,
    fun hG φ _ _ ↦ hι.existsUnique_lift hG φ continuous_of_discreteTopology⟩

end ProCGroups.FreeProC
