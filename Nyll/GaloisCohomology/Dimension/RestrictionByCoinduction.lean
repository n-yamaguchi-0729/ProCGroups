/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoinductionTrace
public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroEquivalence

/-!
# Restriction and the coinduction unit

Restriction is coefficient change by the orbit map followed by evaluation
in Shapiro's lemma. Hence a class killed by restriction to an open subgroup
is killed by its index, in every degree.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups.ContinuousMonoidHom (subtype)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable (H : Subgroup G) (A : TopRep.{u} ℤ G)

/-- Ordinary restriction of a continuous cohomology class to a subgroup. -/
def subgroupRestriction (i : ℕ) :
    continuousCohomology i A →+ continuousCohomology i (res H.subtype A) :=
  (map.{0, u, u} (X := A) (subtype H) (𝟙 (res H.subtype A)) i).hom.toLinearMap.toAddMonoidHom

variable [DiscreteTopology A] (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

/-- Evaluation of the orbit map at one is the identity. -/
theorem coinductionUnit_eval :
    (resFunctor H.subtype).map (coinductionUnit H A hA) ≫
      subgroupCoinducedEval H (res H.subtype A) = 𝟙 (res H.subtype A) := by
  apply ConcreteCategory.hom_ext
  intro a
  change A.ρ 1 a = a
  rw [map_one]
  rfl

/-- Shapiro evaluation on the coefficient unit is ordinary restriction. -/
theorem closedShapiroRestriction_unit (i : ℕ) (x : continuousCohomology i A) :
    closedShapiroRestriction H (res H.subtype A) i
      (map (ContinuousMonoidHom.id G) (coinductionUnit H A hA) i x) =
    subgroupRestriction H A i x := by
  have hm := map_comp.{0, u, u} (X := A) (ContinuousMonoidHom.id G) (subtype H)
    (coinductionUnit H A hA) (subgroupCoinducedEval H (res H.subtype A)) i
  have he := congrArg (fun f : res H.subtype A ⟶ res H.subtype A ↦
    map.{0, u, u} (X := A) (subtype H) f i) (coinductionUnit_eval H A hA)
  exact ConcreteCategory.congr_hom (hm.symm.trans he) x

/-- Applying the coefficient trace after the orbit map multiplies classes by the index. -/
theorem map_coinductionTrace_unit [LocallyCompactSpace G] [H.FiniteIndex]
    (i : ℕ) (x : continuousCohomology i A) :
    map (ContinuousMonoidHom.id G) (coinductionTrace H A) i
      (map (ContinuousMonoidHom.id G) (coinductionUnit H A hA) i x) = H.index • x := by
  have hm := map_coefficient_comp_apply (coinductionUnit H A hA) (coinductionTrace H A) i x
  have he := congrArg (fun f : A ⟶ A ↦ map (ContinuousMonoidHom.id G) f i x)
    (coinductionUnit_trace H A hA)
  exact hm.symm.trans (he.trans (map_nsmul_id_apply A H.index i x))

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- For a closed subgroup, vanishing can be tested before Shapiro evaluation. -/
theorem map_coinductionUnit_eq_zero_iff (hH : IsClosed (H : Set G))
    (i : ℕ) (x : continuousCohomology i A) :
    map (ContinuousMonoidHom.id G) (coinductionUnit H A hA) i x = 0 ↔
      subgroupRestriction H A i x = 0 := by
  rw [← closedShapiroRestriction_unit H A hA]
  exact (map_eq_zero_iff _ (closedShapiroRestriction_injective H hH _ i)).symm

include hA in
/-- A class vanishing on a closed subgroup of finite index is killed by the index. -/
theorem index_smul_eq_zero_of_restriction [H.FiniteIndex] (hH : IsClosed (H : Set G))
    (i : ℕ) (x : continuousCohomology i A) (hx : subgroupRestriction H A i x = 0) :
    H.index • x = 0 := by
  have h := (map_coinductionUnit_eq_zero_iff H A hA hH i x).mpr hx
  rw [← map_coinductionTrace_unit H A hA i x, h]
  rw [map_zero]

end ContinuousCohomology
