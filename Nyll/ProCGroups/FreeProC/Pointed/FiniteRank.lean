/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Interpolation
public import Nyll.ProCGroups.FreeProC.Converging.Rank

/-!
# Finite generation forces a finite pointed basis

A finite tuple can be interpolated on any infinite pointed profinite
space. The resulting finite-range map yields a surjective endomorphism,
contradicting injectivity of the original basis and the Hopf property.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open FiniteGeneration

variable (hC : C.Formation) [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [Nontrivial F]

include hι hC

/-- **Ribes–Zalesskii, Exercise 3.3.7.** A nontrivial free group on
a pointed profinite space is finitely generated precisely when the
space is finite. -/
theorem finite_iff_finitelyGenerated : Finite X ↔ TopologicallyFinitelyGenerated F := by
  constructor
  · intro h
    exact ⟨(Set.finite_range ι).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact hι.generates_range⟩
  intro hfg
  by_contra h
  have : Infinite X := not_finite_iff_infinite.mp h
  have : Infinite {x : X // x ≠ x₀} :=
    Set.infinite_coe_iff.mpr (Set.finite_singleton x₀).infinite_compl
  obtain ⟨s, hg⟩ := hfg
  obtain ⟨e⟩ := (Cardinal.le_def s {x : X // x ≠ x₀}).mp
    ((Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le.trans (Cardinal.aleph0_le_mk _))
  let i : s ↪ X := e.trans (Function.Embedding.subtype _)
  obtain ⟨ψ, hc, hf, hb, he⟩ := exists_pointed_interpolation x₀ i (fun j ↦ (e j).property)
    (Subtype.val : s → F)
  have hgen : TopologicallyGenerates (Set.range ψ) :=
    topologicallyGenerates_mono hg fun y hy ↦ ⟨i ⟨y, hy⟩, he ⟨y, hy⟩⟩
  let f := hι.lift hι.hasOpenNormalBasisInClass ψ hc hb hgen
  have hs : Function.Surjective f := hι.lift_surjective _ _ _ _ _
  obtain ⟨a, ha⟩ :=
    surjContinuousEndomorphismsAreAutomorphisms_of_topologicallyFinitelyGenerated ⟨s, hg⟩ f hs
  have heq : ψ = a ∘ ι := funext fun x ↦
    (hι.lift_apply hι.hasOpenNormalBasisInClass ψ hc hb hgen x).symm.trans (ha _).symm
  rw [heq] at hf
  exact Set.infinite_range_of_injective (a.injective.comp (hι.injective hC)) hf

/-- The free rank is the number of points other than the basepoint. -/
theorem rank_of_finitelyGenerated (hfg : TopologicallyFinitelyGenerated F) :
    topologicalRank F = ((Nat.card X - 1 : ℕ) : Cardinal) := by
  classical
  have : Finite X := (hι.finite_iff_finitelyGenerated hC).mpr hfg
  let := Fintype.ofFinite X
  have h := freeOnFinitePointedDiscreteSpace_has_convergingSetBasis hι
  rw [← h.mk_eq_topologicalRank hC, Cardinal.mk_fintype, Nat.card_eq_fintype_card]
  exact congrArg Nat.cast ((Fintype.card_subtype_compl (fun x : X ↦ x = x₀)).trans
    (congrArg (Fintype.card X - ·) (Fintype.card_subtype_eq x₀)))

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
