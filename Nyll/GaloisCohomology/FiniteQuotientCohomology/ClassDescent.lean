/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CocycleDescent
public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CohomologyInflation
public import Nyll.GaloisCohomology.Topology.ContinuousH0Naturality

/-!
# Finite-stage representatives and detection of zero

A continuous class has a finite-stage representative. If its
inflation is zero, then the class already vanishes at some
refinement. Degree zero follows from the fixed-vector description,
and in higher degrees one descends a primitive.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

open CategoryTheory ContRepresentation TopRep
open ProCGroups.Categorical (quotientMapOfLECont)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable (A : TopRep.{u} ℤ G)

section Invariants

variable [LocallyCompactSpace G] (U : OpenNormalSubgroup G)

/-- Inflation in degree zero keeps the underlying invariant vector. -/
theorem inflation_zero_val (x : Stage A 0 U) :
    ((zeroIso A).hom (inflation A 0 U x)).val =
      ((zeroIso (coefficient A U)).hom x).val.val := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (coefficient A U) 0 x
  rw [inflation_π, zeroIso_hom_π_val, zeroIso_hom_π_val, iCycles_inflation]
  exact cochainInflation_tuple A U 0
    ((homogeneousCochains (coefficient A U)).iCycles 0 z) (fun _ ↦ 1)

/-- No refinement is needed to detect equality in degree zero. -/
theorem inflation_injective_zero : Function.Injective (inflation A 0 U) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (zeroIso (coefficient A U)).hom).1
  apply Subtype.ext
  apply Subtype.ext
  rw [← inflation_zero_val, ← inflation_zero_val, h]

end Invariants

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]

/-- Every continuous class is represented by a class from a finite quotient. -/
theorem exists_class_stage (n : ℕ) (x : continuousCohomology.{0, u, u} n A) :
    ∃ (U : OpenNormalSubgroup G) (y : Stage A n U), inflation A n U y = x := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} A n x
  obtain ⟨U, w, rfl⟩ := exists_cocycle_stage A n z
  exact ⟨U, π.{0, u, u} (coefficient A U) n w, inflation_π A n w⟩

/-- A finite-stage class inflates to zero precisely when it vanishes at a refinement. -/
theorem inflation_eq_zero_iff (n : ℕ) (U : OpenNormalSubgroup G) (x : Stage A n U) :
    inflation A n U x = 0 ↔
      ∃ (V : OpenNormalSubgroup G) (h : V ≤ U), transition A n h x = 0 := by
  constructor
  · intro hx
    cases n with
    | zero =>
      refine ⟨U, le_rfl, ?_⟩
      rw [transition_self]
      exact inflation_injective_zero A U (hx.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨z, rfl⟩ := π_surjective.{0, u} (coefficient A U) (n + 1) x
      rw [inflation_π] at hx
      obtain ⟨c, hc⟩ := exists_boundary_of_π_eq_zero A n _ hx
      obtain ⟨V, h, b, hb⟩ := exists_primitive_refinement A U n z c hc
      refine ⟨V, h, ?_⟩
      rw [transition_π]
      exact π_eq_zero_of_boundary (coefficient A V) n _ b hb
  · rintro ⟨V, h, he⟩
    rw [← inflation_transition A n h, he, map_zero]

end ContinuousCohomology.FiniteQuotient
