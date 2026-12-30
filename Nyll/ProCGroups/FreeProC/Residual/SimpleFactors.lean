/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ResidualCriteria
public import Nyll.ProCGroups.FiniteGroups.SimpleFactors
public import Nyll.ProCGroups.FreeProC.Residual.GeneratorThreshold
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Residuality with prescribed simple composition factors

The generator bound is retained for every use of a given finite
simple group, including nonabelian simple groups.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass

universe u

variable {X : Type u} {C : FiniteGroupClass.{u}} (hC : C.Formation)

open Cardinal

variable (S : Type u) [Group S] [Finite S] [IsSimpleGroup S]

/-- A free group on at least `d(S)` letters is residually a finite group
with every simple factor isomorphic to `S`. -/
theorem residually_simpleFactors (h : (Group.rank S : Cardinal) ≤ #X) :
    (simpleFactors_melnikovFormation S).formation.quotients.IsResiduallyC
      (G := FreeGroup X) :=
  residually_of_rank_le _ (simpleFactors_melnikovFormation S).extensionClosed
    (self_mem_simpleFactors S) h

/-- **Ribes–Zalesskii, Proposition 3.3.15.** If the formation contains
all finite groups with simple factors isomorphic to `S`, residuality
holds as soon as the free rank is at least the generator number of `S`. -/
theorem residually_of_simpleFactors
    (hs : ∀ {Q : Type u} [Group Q], simpleFactors S Q → C Q)
    (h : (Group.rank S : Cardinal) ≤ #X) :
    hC.quotients.IsResiduallyC (G := FreeGroup X) :=
  isResiduallyC_mono _ hC hs (residually_simpleFactors S h)

/-- The result for any abstract free group with a chosen basis. -/
theorem residually_of_freeGroupBasis {G : Type u} [Group G] (B : FreeGroupBasis X G)
    (hs : ∀ {Q : Type u} [Group Q], simpleFactors S Q → C Q)
    (h : (Group.rank S : Cardinal) ≤ #X) :
    hC.quotients.IsResiduallyC (G := G) :=
  isResiduallyC_of_mulEquiv hC B.repr (residually_of_simpleFactors hC S hs h)

end ProCGroups.FreeProC
