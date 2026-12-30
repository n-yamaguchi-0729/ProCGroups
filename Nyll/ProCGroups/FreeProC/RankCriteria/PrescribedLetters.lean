/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.RankCriteria.SectionLifts
public import Nyll.ProCGroups.FreeProC.RankCriteria.SupportBound

/-!
# Proper solutions with prescribed values on letters killed downstairs
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open Characterization FiniteGeneration LocalWeight
open scoped Cardinal

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

include hι

/-- A proper solution realizing a prescribed generating family of the
kernel. All remaining basis elements killed by `φ` are sent to one. -/
theorem exists_proper_lift_on_letters (ha : HasOpenNormalBasisInClass C A)
    (α : A →ₜ* B) (hα : Function.Surjective α)
    (φ : F →ₜ* B) (hφ : Function.Surjective φ)
    {Y : Type u} (a : ConvergingGeneratingMap Y α.toMonoidHom.ker)
    (e : Y ↪ X) (he : ∀ y, φ (ι (e y)) = 1) :
    ∃ ψ : F →ₜ* A, Function.Surjective ψ ∧ α.comp ψ = φ ∧
      (∀ y, ψ (ι (e y)) = (a y).val) ∧ (∀ x, φ (ι x) = 1 → x ∉ Set.range e → ψ (ι x) = 1) := by
  have hg := topologicallyGenerates_range_comp_of_surjective φ hφ ι hι.generates_range
  obtain ⟨ξ, hc, ht, hp, hx, hy⟩ := exists_generating_section_lift α hα (φ ∘ ι)
    (hι.convergesToOneAlongOpenSubgroups.comp φ) hg a e he
  obtain ⟨ψ, hs, h, hh⟩ := hι.exists_proper_lift_of_generators ha α φ ξ hc ht hp
  exact ⟨ψ, hs, h, fun y ↦ (hh _).trans (hx y),
    fun x hx' hne ↦ (hh _).trans (hy x hx' hne)⟩

/-- For a smaller-weight base, it suffices that the kernel has
convergent generator rank at most the cardinality of the free basis. -/
theorem hasProperLifts_of_kernel_rank [Infinite X] (ha : HasOpenNormalBasisInClass C A)
    (α : A →ₜ* B) (hα : Function.Surjective α)
    (hb : localWeight B < #X) (hk : convergentGeneratorRank α.toMonoidHom.ker ≤ some (#X)) :
    HasProperLifts F α := by
  intro φ hφ
  have : CompactSpace α.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker α).isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨a⟩ := (convergentGeneratorRank_le_iff_family X).mp hk
  have he := (hι.convergesToOneAlongOpenSubgroups.comp φ).mk_one_fiber hb
  obtain ⟨e⟩ := Cardinal.eq.mp he.symm
  let i : X ↪ X := ⟨fun x ↦ (e x).val, Subtype.val_injective.comp e.injective⟩
  obtain ⟨ψ, hs, hp, _⟩ := hι.exists_proper_lift_on_letters ha α hα φ hφ a i (fun y ↦
    (e y).property)
  exact ⟨ψ, hs, hp⟩

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
