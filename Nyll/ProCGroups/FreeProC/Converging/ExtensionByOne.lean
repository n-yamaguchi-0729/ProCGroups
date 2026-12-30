/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Extending convergent families by the identity
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Generation

variable {X Y : Type*} {G : Type*} [Group G] [TopologicalSpace G]
    {φ : X → G} (e : X ↪ Y)

/-- A convergent family remains convergent when padded by identity
elements on the complement of its index set. -/
theorem FamilyConvergesToOneAlongOpenSubgroups.extend_one
    (hφ : FamilyConvergesToOneAlongOpenSubgroups φ) :
    FamilyConvergesToOneAlongOpenSubgroups (Function.extend e φ 1) := by
  intro U
  apply ((hφ U).image e).subset
  intro y hy
  by_cases h : ∃ x, e x = y
  · obtain ⟨x, rfl⟩ := h
    refine ⟨x, ?_, rfl⟩
    change Function.extend e φ 1 (e x) ∉ U at hy
    rwa [e.injective.extend_apply] at hy
  · apply False.elim
    apply hy
    rw [Function.extend_apply' _ _ _ h]
    exact U.one_mem

/-- Restriction along an injection preserves convergence to one. -/
theorem FamilyConvergesToOneAlongOpenSubgroups.comp_embedding
    {ψ : Y → G} (hψ : FamilyConvergesToOneAlongOpenSubgroups ψ) :
    FamilyConvergesToOneAlongOpenSubgroups (ψ ∘ e) := by
  intro U
  exact (hψ U).preimage e.injective.injOn

variable [IsTopologicalGroup G]

/-- Adding identities does not change topological generation. -/
theorem generates_extend_one_iff :
    TopologicallyGenerates (Set.range (Function.extend e φ 1)) ↔
      TopologicallyGenerates (Set.range φ) := by
  constructor
  · intro hg
    apply topologicallyGenerates_insert_one_iff.mp
    apply topologicallyGenerates_mono hg
    rintro _ ⟨y, rfl⟩
    by_cases h : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := h
      exact Set.mem_insert_of_mem _ ⟨x, (e.injective.extend_apply φ 1 x).symm⟩
    · exact Or.inl (Function.extend_apply' _ _ _ h)
  · intro hg
    apply topologicallyGenerates_mono hg
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, e.injective.extend_apply φ 1 x⟩

/-- A converging generating map padded by identities. -/
noncomputable def ConvergingGeneratingMap.extendOne (φ : ConvergingGeneratingMap X G) :
    ConvergingGeneratingMap Y G where
  toFun := Function.extend e φ 1
  convergesToOneAlongOpenSubgroups := φ.convergesToOneAlongOpenSubgroups.extend_one e
  generates := (generates_extend_one_iff e).mpr φ.generates

end ProCGroups.FreeProC
