/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FiniteRank
public import Nyll.ProCGroups.FreeProC.RankCriteria.FreeRank

/-!
# Pointed free groups and finite quotients
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open Characterization FiniteGeneration LocalWeight
open scoped Cardinal

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

include hι

/-- Every finite group in the formation is a continuous quotient of
the pointed free group on any infinite profinite space. -/
theorem exists_surjection_of_infinite [Infinite X] (hC : C.Formation)
    {A : Type u} [Group A] [TopologicalSpace A] [DiscreteTopology A] (ha : C A) :
    ∃ π : F →ₜ* A, Function.Surjective π := by
  have : Finite A := C.finite ha
  have : IsTopologicalGroup A := isTopologicalGroup_of_discreteTopology
  have : Infinite {x : X // x ≠ x₀} :=
    Set.infinite_coe_iff.mpr (Set.finite_singleton x₀).infinite_compl
  obtain ⟨e⟩ := (Cardinal.le_def A {x : X // x ≠ x₀}).mp
    ((Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans (Cardinal.aleph0_le_mk _))
  let i : A ↪ X := e.trans (Function.Embedding.subtype _)
  obtain ⟨ψ, hc, _, hb, he⟩ := exists_pointed_interpolation x₀ i (fun a ↦ (e a).property)
    (id : A → A)
  have hg : TopologicallyGenerates (Set.range ψ) := by
    apply top_unique
    intro a _
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i a, he a⟩)
  exact ⟨_, hι.lift_surjective
    (HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed ha) ψ hc hb hg⟩

/-- An infinite pointed basis gives a nontrivial free group as soon
as the formation contains a nontrivial group. -/
theorem nontrivial_of_infinite [Infinite X] (hC : C.Formation)
    {A : Type u} [Group A] [Nontrivial A] (ha : C A) : Nontrivial F := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨_, hp⟩ := hι.exists_surjection_of_infinite hC ha
  exact hp.nontrivial

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
