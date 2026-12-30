/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.ClassDescent
public import Nyll.ProCGroups.DirectSystems.UniversalProperty

/-!
# Continuous cohomology as a direct limit of finite quotients

Ribes–Zalesskii, Corollary 6.5.6(a). Use all open normal subgroups
ordered by reverse inclusion. The resulting abelian-group direct
limit maps isomorphically onto the actual continuous cohomology
group, with the canonical maps given by inflation.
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

open ProCGroups.DirectSystems

variable (n : ℕ)

/-- Finite-quotient cohomology indexed by reverse inclusion. -/
abbrev family (i : (OpenNormalSubgroup G)ᵒᵈ) : Type u :=
  Stage A n (OrderDual.ofDual i)

/-- Inflation from a coarser to a finer quotient in the directed system. -/
def refineMap (i j : (OpenNormalSubgroup G)ᵒᵈ) (h : i ≤ j) :
    family A n i →+ family A n j :=
  transition A n (U := OrderDual.ofDual i) (V := OrderDual.ofDual j) h

/-- The finite quotient maps satisfy the directed system identities. -/
theorem directedSystem [LocallyCompactSpace G] :
    DirectedSystem (family A n) (refineMap A n · · ·) where
  map_self {i} x := transition_self A n (U := OrderDual.ofDual i) x
  map_map {k j i} h l x := transition_comp A n (U := OrderDual.ofDual i)
    (V := OrderDual.ofDual j) (W := OrderDual.ofDual k) h l x

/-- The stage maps into the cohomology of the ambient group. -/
def stageMap (i : (OpenNormalSubgroup G)ᵒᵈ) :
    family A n i →+ continuousCohomology.{0, u, u} n A :=
  inflation A n (OrderDual.ofDual i)

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]

/-- The canonical maps to continuous cohomology have the direct-limit universal property. -/
theorem isDirectLimit : IsDirectLimit (refineMap A n) (stageMap A n) := by
  apply isDirectLimit_of_representatives
  · intro i j h x
    exact inflation_transition A n (U := OrderDual.ofDual i) (V := OrderDual.ofDual j) h x
  · intro x
    obtain ⟨U, y, hy⟩ := exists_class_stage A n x
    exact ⟨OrderDual.toDual U, y, hy⟩
  · intro i x hx
    obtain ⟨V, h, he⟩ := (inflation_eq_zero_iff A n (OrderDual.ofDual i) x).mp hx
    exact ⟨OrderDual.toDual V, h, he⟩

open Classical in
/-- The direct limit of finite quotient cohomology is continuous cohomology. -/
def directLimitEquiv :
    AddCommGroup.DirectLimit (family A n) (refineMap A n) ≃+
      continuousCohomology.{0, u, u} n A :=
  ((isDirectLimit_of (refineMap A n)).existsUnique_equiv (isDirectLimit A n)).exists.choose

open Classical in
/-- On every finite quotient the comparison is the original inflation map. -/
theorem directLimitEquiv_of (U : OpenNormalSubgroup G) (x : Stage A n U) :
    directLimitEquiv A n
        (AddCommGroup.DirectLimit.of (family A n) (refineMap A n) (OrderDual.toDual U) x) =
      inflation A n U x :=
  DFunLike.congr_fun
    (((isDirectLimit_of (refineMap A n)).existsUnique_equiv (isDirectLimit A n)).exists.choose_spec
      (OrderDual.toDual U)) x

end ContinuousCohomology.FiniteQuotient
