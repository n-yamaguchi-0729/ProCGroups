/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InvariantBases.CharacterRelation
public import Nyll.ProCGroups.FreeProC.InvariantBases.DisjointMotions
public import Nyll.ProCGroups.FreeProC.InvariantBases.NonconstantCoordinates
public import Nyll.ProCGroups.FreeProC.PointedRank.UnpointedSpace

/-!
# Failure of invariance of every converging basis

Disjoint motions of the generating space force a relation between
four translates of a character. Single-letter characters on a stable
basis would violate that relation. This works over every formation
containing a nontrivial cyclic member.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnSpace C ι)

open LocalWeight
open scoped Cardinal

variable [AddCommGroup X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [Infinite X]
    {I : Type u} {μ : I → F}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I F μ)

include hι hμ

/-- A nonconstant character supported at one letter obstructs invariance
of the converging basis under the induced automorphisms. -/
theorem not_invariant_of_character {A : Type u} [CommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] {i : I} (χ : F →ₜ* A)
    (hn : χ (μ i) ≠ 1) (hχ : ∀ j, j ≠ i → χ (μ j) = 1)
    {x y : X} (hxy : χ (ι x) ≠ χ (ι y)) :
    ¬ ∀ e : X ≃ₜ X, Set.MapsTo (hι.inducedAut e) (Set.range μ) (Set.range μ) := by
  intro h
  have : IsTopologicalGroup A := isTopologicalGroup_of_discreteTopology
  have hc := χ.continuous.comp (freeOnSpace_iff.mp hι).2.1
  obtain ⟨e, d, he, hd, hed, ht⟩ := exists_disjoint_motions hc (x := x) (y := y) hxy
  have hr := hι.relation_of_disjoint χ e d ht (μ i)
  rw [hι.single_letter_character_killed hμ hχ e (h e) he,
    hι.single_letter_character_killed hμ hχ d (h d) hd,
    hι.single_letter_character_killed hμ hχ _ (h _) hed, mul_one, mul_one] at hr
  exact hn hr.symm

/-- **Ribes–Zalesskii, Theorem 3.5.13.** On the space underlying an
infinite profinite abelian group, no converging basis is invariant
under all homeomorphisms of the original generating space, provided
the formation contains a nontrivial cyclic group. -/
theorem not_invariant (hC : C.Formation) {A : Type u} [Group A]
    [IsCyclic A] [Nontrivial A] (ha : C A) :
    ¬ ∀ e : X ≃ₜ X, Set.MapsTo (hι.inducedAut e) (Set.range μ) (Set.range μ) := by
  let : CommGroup A := IsCyclic.commGroup
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : IsTopologicalGroup A := isTopologicalGroup_of_discreteTopology
  have : Finite A := C.finite ha
  have hp := HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed ha
  obtain ⟨a, hn, hg⟩ := exists_nontrivial_singleton_topologicalGenerator (A := A)
  have : Nontrivial F := hι.nontrivial_of_generating hp (fun _ ↦ a) continuous_const
    (topologicallyGenerates_mono hg (Set.singleton_subset_iff.mpr ⟨0, rfl⟩))
  have he : #I = rho X := Option.some.inj ((hμ.convergentGeneratorRank_eq hC).symm.trans
    ((hι.isFreeOfRank_rho hC).rank_eq hC))
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp ((aleph0_le_rho X).trans_eq he.symm)
  obtain ⟨i, χ, hi, hχ, x, y, hxy⟩ := hι.exists_nonconstant_character hμ hp hn hg
  exact hι.not_invariant_of_character hμ χ (hi.symm ▸ hn) hχ hxy

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnSpace
