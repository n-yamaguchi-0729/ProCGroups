/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.InfiniteBasis
public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.AbelianBounds
public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PrimeRank

/-!
# The p-rank of a free pro-C group

For a finite basis, elementary abelian quotients are bounded by the
number of generators. The standard coordinate vectors realize equality.
The infinite case follows from the rank at any finite simple target.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation ProC
open scoped Cardinal

universe u

variable {C : FiniteGroupClass.{u}} {X F : Type u}
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {S : Type u} [CommGroup S] [TopologicalSpace S] [DiscreteTopology S]

include hι

/-- For any abelian simple member of C the S-rank equals the size of a
converging free basis. -/
theorem simpleRank_free_abelian [IsSimpleGroup S] (hC : C.Formation)
    (hS : C S) : simpleRank S F = #X := by
  classical
  rcases finite_or_infinite X with hX | hX
  · have : Finite S := C.finite hS
    have hp : (Nat.card S).Prime := CommGroup.is_simple_iff_prime_card.mp inferInstance
    have : IsCyclic S := isCyclic_of_prime_card (hp := ⟨hp⟩) rfl
    have hpow : HasOpenNormalBasisInClass C (X → S) :=
      HasOpenNormalBasisInClass.pi hC fun _ ↦ .of_finite_discrete_mem hS
    obtain ⟨g, _, hg⟩ := exists_nontrivial_singleton_topologicalGenerator (A := S)
    let a : ConvergingGeneratingMap X (X → S) :=
      ⟨fun i ↦ Pi.mulSingle i g, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _,
        topologicallyGenerates_mulSingle hg⟩
    obtain ⟨f, hf, _⟩ := exists_epimorphism_on_basis hι hpow a
    exact le_antisymm (simpleRank_le_of_finite_generators S hι.generates_range)
      (exists_surjective_power_iff.mp ⟨f, hf⟩)
  · exact simpleRank_free_infinite hι hC hS

/-- **Ribes–Zalesskii, Lemma 8.2.7(a).** If C contains a cyclic group of
order p, the p-rank of the free group is the cardinal of the basis. -/
theorem pRank_free_of_card {p : ℕ} [Fact p.Prime] (hC : C.Formation)
    (hS : C S) (hc : Nat.card S = p) : pRank p F = #X := by
  have := isSimpleGroup_of_prime_card hc
  exact (pRank_eq_of_card F hc).trans (simpleRank_free_abelian hι hC hS)

end ProCGroups.NormalSubgroups
