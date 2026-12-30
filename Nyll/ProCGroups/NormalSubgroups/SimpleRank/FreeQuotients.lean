/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.Monotonicity
public import Nyll.ProCGroups.FreeProC.RankCriteria.GeneratorBounds
public import Nyll.ProCGroups.ProC.InverseLimits.ContinuousExtensions

/-!
# Simple quotients of free pro-C groups

A finite group in the formation is a quotient of a given free pro-C
group precisely when its generating rank is at most the cardinal of
the free basis. This includes bases on which the universal property
only concerns generating families.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation FiniteGeneration ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {S : Type u} [Group S] [TopologicalSpace S]

include hι

/-- A converging generating family in a pro-C group yields an epimorphism
from the free group on any basis indexed by the same set. -/
theorem exists_epimorphism_on_basis [IsTopologicalGroup S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] (hS : HasOpenNormalBasisInClass C S)
    (a : ConvergingGeneratingMap X S) :
    ∃ f : F →ₜ* S, Function.Surjective f ∧ ∀ x, f (ι x) = a x := by
  let f := hι.liftConvergingGeneratingMap hS a
  have he (x : X) : f (ι x) = a x := hι.liftConvergingGeneratingMap_apply _ _ _
  refine ⟨f, ?_, he⟩
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f a.generates
  rintro _ ⟨x, rfl⟩
  exact ⟨ι x, he x⟩

variable [DiscreteTopology S]

/-- A finite member of C is a quotient if and only if the basis of F
is at least as large as a smallest generating set. -/
theorem exists_epimorphism_iff_generator_bound (hS : C S) :
    (∃ f : F →ₜ* S, Function.Surjective f) ↔ topologicalRank S ≤ #X := by
  have : Finite S := C.finite hS
  constructor
  · rintro ⟨f, hf⟩
    have h := topologicallyGenerates_range_comp_of_surjective f hf ι hι.generates_range
    exact (topologicalRank_le_mk_of_topologicallyGenerates h).trans Cardinal.mk_range_le
  intro hr
  obtain ⟨Y, hy, he⟩ := exists_topologicallyGenerates_card_eq_topologicalRank (G := S)
  obtain ⟨e⟩ := (Cardinal.le_def Y X).mp (he.le.trans hr)
  let a : ConvergingGeneratingMap Y S :=
    ⟨Subtype.val, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _,
      by rwa [Subtype.range_coe]⟩
  obtain ⟨f, hf, _⟩ := exists_epimorphism_on_basis hι
    (HasOpenNormalBasisInClass.of_finite_discrete_mem hS) (a.extendOne e)
  exact ⟨f, hf⟩

/-- The S-rank of a free pro-C group is positive exactly when its basis
has enough elements to generate S. -/
theorem simpleRank_pos_iff_generator_bound [IsSimpleGroup S] (hS : C S) :
    0 < simpleRank S F ↔ topologicalRank S ≤ #X := by
  rw [pos_iff_ne_zero, Ne, simpleRank_eq_zero_iff, not_not]
  exact exists_epimorphism_iff_generator_bound hι hS

end ProCGroups.NormalSubgroups
