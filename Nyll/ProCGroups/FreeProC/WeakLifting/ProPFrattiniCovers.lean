/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.PrimeExponent
public import Nyll.ProCGroups.FreeProC.WeakLifting.FreeRetracts
public import Nyll.ProCGroups.FreeProC.WeakLifting.ProperSolutions

/-!
# Free Frattini covers of pro-p groups

The independent prime quotients of a pro-p group supply a canonical
index type for a minimal free presentation. Lifting the coordinate
projection to the group is automatic for the free source. The two
Frattini kernel computations ensure minimality and surjectivity.
-/

@[expose] public section

namespace ProCGroups

open ClassFieldTower.ProP ProC FiniteGroupClass FreeProC NormalSubgroups

universe u

/-- Finite p-groups form a variety. -/
theorem FiniteGroupClass.pGroup_variety (p : ℕ) [Fact p.Prime] : (pGroup.{u} p).Variety :=
  ⟨pGroup_subgroupClosed p, (pGroup_formation p).quotientClosed,
    (pGroup_formation p).finiteProductClosed⟩

namespace FreeProC

open Characterization

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A lift of the coordinate vectors of any elementary abelian
Frattini quotient gives a minimal free presentation. -/
theorem IsEpimorphicallyFreeProCGroupOnConvergingSet.exists_frattini_cover
    {X F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ι : X → F}
    (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := pGroup p) X F ι)
    (hG : HasPGroupOpenNormalBasis p G) (π : G →ₜ* (X → Multiplicative (ZMod p)))
    (hπ : Function.Surjective π) (hk : π.toMonoidHom.ker ≤ profiniteFrattini G) :
    ∃ f : F →ₜ* G, Function.Surjective f ∧ f.toMonoidHom.ker ≤ profiniteFrattini F ∧
      π.comp f = hι.primeQuotient := by
  obtain ⟨f, he⟩ :=
    hι.exists_lift_along_epimorphism (pGroup_variety p) hG π hπ hι.primeQuotient
  have hs : Function.Surjective (π.comp f) := by rw [he]; exact hι.primeQuotient_surjective
  refine ⟨f, surjective_of_frattini_lift hπ hk f hs, ?_, he⟩
  rw [← hι.ker_primeQuotient, ← he]
  intro x hx
  change π (f x) = 1
  rw [show f x = 1 from hx, map_one]

/-- Every pro-p group has a free Frattini cover on a converging
basis of cardinality equal to its p-rank. No finite generation
hypothesis is imposed. -/
theorem exists_free_proP_frattini_cover (hG : HasPGroupOpenNormalBasis p G) :
    ∃ f : freeOnSet (pGroup_formation p) (simpleBasis (Multiplicative (ZMod p)) G) →ₜ* G,
      Function.Surjective f ∧ f.toMonoidHom.ker ≤ profiniteFrattini _ := by
  have hι := freeOnSet_isFree (pGroup_formation p) (simpleBasis (Multiplicative (ZMod p)) G)
  obtain ⟨f, hf, hk, _⟩ := hι.exists_frattini_cover hG (simplePowerProjection _ G)
    (simplePowerProjection_surjective _ G) (Frattini.ker_primePowerProjection hG).le
  exact ⟨f, hf, hk⟩

end FreeProC

end ProCGroups
