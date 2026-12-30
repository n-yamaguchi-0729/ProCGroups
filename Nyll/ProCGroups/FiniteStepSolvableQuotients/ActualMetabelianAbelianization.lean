/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation

/-!
# The original abelian quotient of an actual metabelian group

The projection and inherited pro-p structures are constructed for the original group,
independently of any chosen free presentation or Fox coordinates.
-/

@[expose] public section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.ProC ProCGroups.Abelian

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The original metabelian quotient projects to the original topological abelianization. -/
def metabelianAbelianProjection : MaxSolvQuot G 2 →ₜ* TopologicalAbelianization G :=
  ProCGroups.QuotientGroup.liftₜ (topDerivedTop G 2) (TopologicalAbelianization.mkₜ G) (by
    rw [TopologicalAbelianization.ker_mk]
    change topDerivedTop G 2 ≤ topDerivedTop G 1
    exact topDerivedTop_antitone (by decide))

/-- The original abelian projection has the expected value on every representative. -/
theorem metabelianAbelianProjection_apply_mk (g : G) :
    metabelianAbelianProjection G (toMaxSolvQuot G 2 g) =
      TopologicalAbelianization.mk G g := rfl

/-- Every original abelian class is the image of an original metabelian class. -/
theorem metabelianAbelianProjection_surjective :
    Function.Surjective (metabelianAbelianProjection G) := by
  intro a
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G a
  exact ⟨toMaxSolvQuot G 2 g, rfl⟩

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The actual metabelian quotient inherits the original pro-p structure. -/
theorem metabelian_hasPGroupOpenNormalBasis
    (p : ℕ) [Fact p.Prime] (hG : HasPGroupOpenNormalBasis p G) :
    HasPGroupOpenNormalBasis p (MaxSolvQuot G 2) := by
  let : TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (topDerivedTop G 2) (inferInstance : IsClosed (topDerivedTop G 2 : Set G))
  exact HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    hG (continuousToMaxSolvQuot G 2) (continuousToMaxSolvQuot_surjective G 2)

/-- The original topological abelianization inherits the original pro-p structure. -/
theorem abelianization_hasPGroupOpenNormalBasis
    (p : ℕ) [Fact p.Prime] (hG : HasPGroupOpenNormalBasis p G) :
    HasPGroupOpenNormalBasis p (TopologicalAbelianization G) := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  exact HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    hG (TopologicalAbelianization.mkₜ G) (TopologicalAbelianization.surjective_mk G)

end ProCGroups.FiniteStepSolvableQuotients
