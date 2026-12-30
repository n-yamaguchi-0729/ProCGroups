/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InvariantBases.SingleLetterCharacters
public import Nyll.ProCGroups.FreeProC.PointedRank.HomeomorphismAction

/-!
# Nonconstant restrictions of characters
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnSpace C ι)

variable {I : Type u} {μ : I → F}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I F μ)
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Finite A] [DiscreteTopology A]

include hι hμ

/-- An infinite converging basis gives infinitely many distinct
single-letter characters into a nontrivial finite cyclic group. At
least one restricts nonconstantly to the topological generators. -/
theorem exists_nonconstant_character [Infinite I] [Nonempty X]
    (ha : HasOpenNormalBasisInClass C A) {a : A} (hn : a ≠ 1)
    (hg : TopologicallyGenerates {a}) :
    ∃ (i : I) (χ : F →ₜ* A), χ (μ i) = a ∧ (∀ j, j ≠ i → χ (μ j) = 1) ∧
      ∃ x y, χ (ι x) ≠ χ (ι y) := by
  choose χ hx hy using hμ.exists_single_letter_character ha hg
  have hi : Function.Injective χ := by
    intro i j he
    by_contra hne
    exact hn ((hx i).symm.trans
      ((DFunLike.congr_fun he (μ i)).trans (hy j i hne)))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  by_contra h
  have hc (i : I) (x : X) : χ i (ι x) = χ i (ι x₀) :=
    Classical.byContradiction fun hn ↦ h ⟨i, χ i, hx i, hy i, x, x₀, hn⟩
  have hin : Function.Injective (fun i ↦ χ i (ι x₀)) := by
    intro i j he
    exact hi (hι.hom_ext fun x ↦ (hc i x).trans (he.trans (hc j x).symm))
  have : Finite I := Finite.of_injective _ hin
  exact not_finite I

omit [Finite A] [IsTopologicalGroup A] in
/-- If a reindexing changes the restriction of a single-letter character,
the distinguished letter must be carried into its kernel. -/
theorem single_letter_character_killed {i : I} {χ : F →ₜ* A}
    (hχ : ∀ j, j ≠ i → χ (μ j) = 1) (e : X ≃ₜ X)
    (he : Set.MapsTo (hι.inducedAut e) (Set.range μ) (Set.range μ))
    (hn : (χ ∘ ι) ∘ e ≠ χ ∘ ι) : χ (hι.inducedAut e (μ i)) = 1 := by
  obtain ⟨j, hj⟩ := he (Set.mem_range_self i)
  by_cases h : j = i
  · rw [h] at hj
    have hs := hμ.single_letter_character_fixed hχ _ he hj.symm
    apply False.elim
    apply hn
    funext x
    exact (congrArg χ (hι.inducedAut_apply e x)).symm.trans (DFunLike.congr_fun hs (ι x))
  · exact (congrArg χ hj).symm.trans (hχ j h)

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
