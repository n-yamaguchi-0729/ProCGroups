/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InvariantBases.NoInvariantBasis

/-!
# When does an invariant converging basis exist?
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnSpace C ι)

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

include hι

omit [CompactSpace X] [T2Space X] in
/-- On a finite profinite space the original family is a converging
basis, and every homeomorphism permutes it. -/
theorem invariant_of_finite [Finite X] :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι ∧
      ∀ e : X ≃ₜ X, (hι.inducedAut e) '' Set.range ι = Set.range ι := by
  refine ⟨hι.converging_of_discrete, fun e ↦ ?_⟩
  rw [← Set.range_comp]
  have he : hι.inducedAut e ∘ ι = ι ∘ e := funext (hι.inducedAut_apply e)
  rw [he, EquivLike.range_comp]

/-- For the underlying space of a profinite abelian group and any
nontrivial variety, an invariant converging basis exists precisely
when the space is finite. -/
theorem exists_invariant_iff_finite [AddCommGroup X] [IsTopologicalAddGroup X]
    (hV : C.Variety) {A : Type u} [Group A] [Nontrivial A] (ha : C A) :
    (∃ (I : Type u) (μ : I → F),
      IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I F μ ∧
      ∀ e : X ≃ₜ X, (hι.inducedAut e) '' Set.range μ = Set.range μ) ↔ Finite X := by
  constructor
  · rintro ⟨I, μ, hμ, h⟩
    by_contra hn
    have : Infinite X := not_finite_iff_infinite.mp hn
    obtain ⟨a, hne⟩ := exists_ne (1 : A)
    have : Nontrivial (Subgroup.zpowers a) :=
      ⟨⟨a, Subgroup.mem_zpowers a⟩, 1, fun he ↦ hne (congrArg Subtype.val he)⟩
    apply hι.not_invariant hμ (variety_formation hV C.isomClosed)
      (hV.subgroupClosed (Subgroup.zpowers a) ha)
    intro e x hx
    exact (h e).le ⟨x, hx, rfl⟩
  intro hf
  exact ⟨X, ι, hι.invariant_of_finite⟩

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
