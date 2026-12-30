/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.GeneratingSurjections
public import Nyll.ProCGroups.FreeProC.PointedRank.OpenRelations
public import Nyll.ProCGroups.FreeProC.PointedRank.SmallBaseLifting
public import Nyll.ProCGroups.FreeProC.PointedRank.TrivialClass

/-!
# Finding a converging basis on a pointed free group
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

/-- For an infinite basis space one can take a converging basis
indexed by its clopens, for any formation. -/
theorem isFreeOfRank_rho [Infinite X] (hC : C.Formation) : IsFreeOfRank C F (rho X) := by
  rcases subsingleton_or_nontrivial F with ht | ht
  · apply IsFreeOfRank.of_trivial_class hι.hasOpenNormalBasisInClass
    intro A _ ha
    rcases subsingleton_or_nontrivial A with h | h
    · exact h
    · have := hι.nontrivial_of_infinite hC ha
      exact (not_subsingleton F ht).elim
  exact HasStrongLiftingProperty.isFreeOfRank hC hι.hasOpenNormalBasisInClass
    (hι.hasStrongLiftingProperty hC) (hι.localWeight_eq_rho hC).symm (aleph0_le_rho X)

/-- **Ribes–Zalesskii, Proposition 3.5.12.** A group free on a pointed
profinite space has a converging free basis. When the collection of
open equivalence relations is finite the basis is finite, and otherwise
one can index it by all those relations. -/
theorem exists_converging_basis (hC : C.Formation) :
    ∃ (Y : Type u) (a : Y → F),
      IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y F a ∧
      (Finite (DiscreteQuotient X) → Finite Y) ∧
      (Infinite (DiscreteQuotient X) → #Y = #(DiscreteQuotient X)) := by
  rcases finite_or_infinite (DiscreteQuotient X) with hf | hi
  · have : Finite X := (finite_discreteQuotient_iff X).mp hf
    exact ⟨_, _, freeOnFinitePointedDiscreteSpace_has_convergingSetBasis hι,
      fun _ ↦ inferInstance, fun h ↦ (h.not_finite hf).elim⟩
  · have : Infinite X := not_finite_iff_infinite.mp
      (fun h ↦ hi.not_finite ((finite_discreteQuotient_iff X).mpr h))
    obtain ⟨a, ha⟩ := (hι.isFreeOfRank_rho hC).exists_basis (mk_discreteQuotient X)
    exact ⟨_, a, ha, fun h ↦ h, fun _ ↦ rfl⟩

/-- The exact rank in the infinite case for every formation containing
a nontrivial group. -/
theorem rank_eq_mk_discreteQuotient (hC : C.Formation) [Infinite (DiscreteQuotient X)]
    {A : Type u} [Group A] [Nontrivial A] (ha : C A) :
    convergentGeneratorRank F = some (#(DiscreteQuotient X)) := by
  have : Infinite X := not_finite_iff_infinite.mp
    (fun h ↦ (inferInstance : Infinite (DiscreteQuotient X)).not_finite
      ((finite_discreteQuotient_iff X).mpr h))
  have : Nontrivial F := hι.nontrivial_of_infinite hC ha
  rw [mk_discreteQuotient X]
  exact (hι.isFreeOfRank_rho hC).rank_eq hC

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
