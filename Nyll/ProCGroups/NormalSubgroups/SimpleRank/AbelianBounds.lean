/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PowerQuotients
public import Nyll.ProCGroups.FreeProC.Examples.CoordinateVectors
public import Nyll.ProCGroups.FiniteGeneration.Basic

/-!
# Finite generators and elementary abelian quotients

A finite generating family of a power of a cyclic group can be realized
by the images of standard vectors in the corresponding finite power.
This bounds the multiplicity of each abelian simple quotient.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation FiniteGeneration
open scoped Cardinal

universe u v w

variable {X : Type u} [Finite X] {S : Type v} [CommGroup S] [TopologicalSpace S]
  [DiscreteTopology S]

/-- A generating family indexed by X in a power of a finite cyclic group
gives a quotient map from the power on X. -/
theorem exists_epimorphism_of_cyclic_power_generators [Finite S] [IsCyclic S]
    {J : Type w} {a : X → J → S} (ha : TopologicallyGenerates (Set.range a)) :
    ∃ f : (X → S) →ₜ* (J → S), Function.Surjective f := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := S)
  choose n hn using fun x j ↦ Subgroup.mem_zpowers_iff.mp (hs (a x j))
  let f : (X → S) →ₜ* (J → S) :=
    { toFun := fun b j ↦ ∏ x, b x ^ n x j
      map_one' := by
        funext j
        simp only [Pi.one_apply, one_zpow, Finset.prod_const_one]
      map_mul' := by
        intro b c
        funext j
        simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨f, continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f ha ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨Pi.mulSingle x s, funext fun j ↦ ?_⟩
  change (∏ i, (Pi.mulSingle x s : X → S) i ^ n i j) = a x j
  rw [Finset.prod_eq_single_of_mem x (Finset.mem_univ _), Pi.mulSingle_eq_same, hn]
  intro i _ hi
  rw [Pi.mulSingle_eq_of_ne hi, one_zpow]

variable (S) [IsSimpleGroup S]

/-- For a finite generating family the S-rank at an abelian simple group
is at most the number of generators. -/
theorem simpleRank_le_of_finite_generators {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ι : X → G}
    (hι : TopologicallyGenerates (Set.range ι)) :
    simpleRank S G ≤ #X := by
  have hp : (Nat.card S).Prime := CommGroup.is_simple_iff_prime_card.mp inferInstance
  have : Finite S := Nat.finite_of_card_ne_zero hp.ne_zero
  have : IsCyclic S := isCyclic_of_prime_card (hp := ⟨hp⟩) rfl
  have hg := topologicallyGenerates_range_comp_of_surjective
    (simplePowerProjection S G) (simplePowerProjection_surjective S G) ι hι
  obtain ⟨f, hf⟩ := exists_epimorphism_of_cyclic_power_generators hg
  exact (Cardinal.le_def _ _).mpr (embedding_of_surjective_powers f hf)

end ProCGroups.NormalSubgroups
