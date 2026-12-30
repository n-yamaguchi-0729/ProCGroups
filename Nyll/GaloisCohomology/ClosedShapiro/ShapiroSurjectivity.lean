/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroMap
public import Nyll.GaloisCohomology.ClosedShapiro.CocycleCriteria
public import Nyll.GaloisCohomology.ClosedShapiro.CochainExtension

/-!
# Surjectivity of continuous Shapiro evaluation

The extension of cochains commutes with the differential and takes
the zero cochain to zero. Every cocycle thus lifts to a cocycle
whose Shapiro image is the original cocycle.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) (A : TopRep.{u} ℤ H)

namespace ClosedShapiro

variable [LocallyCompactSpace H]

/-- The cochain extension commutes with the differential. -/
theorem extend_d (n : ℕ) (c : (homogeneousCochains.{0, u, u} A).X n) :
    (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).d n (n + 1) (extend H hH A n c) =
      extend H hH A (n + 1) ((homogeneousCochains.{0, u, u} A).d n (n + 1) c) := by
  apply evaluate_injective
  apply ContinuousMap.ext
  intro a
  rw [evaluate_d, evaluate_extend, evaluate_extend, pullback_d]

/-- Extension of the zero cochain. -/
theorem extend_zero (n : ℕ) : extend H hH A n 0 = 0 := by
  apply evaluate_injective
  rw [evaluate_extend, evaluate_zero]
  apply ContinuousMap.ext
  intro a
  change resolutionTupleContinuousLinearEquiv H A (n + 1) 0
    (ProCGroups.ProC.ClosedCosets.retract H hH ∘ a) = 0
  rw [map_zero, zero_apply]

end ClosedShapiro

open ClosedShapiro

include hH in
/-- The Shapiro map is surjective for a closed subgroup, in every degree. -/
theorem closedShapiroRestriction_surjective (n : ℕ) :
    Function.Surjective (closedShapiroRestriction H A n) := by
  let : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  intro x
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} A n x
  let c := (homogeneousCochains.{0, u, u} A).iCycles n z
  let B := subgroupCoinduced H A
  have hc : (homogeneousCochains.{0, u, u} B).d n (n + 1) (extend H hH A n c) = 0 := by
    rw [extend_d, iCycles_closed, extend_zero]
  let w := cocycleOfClosed B n (extend H hH A n c) hc
  refine ⟨π.{0, u, u} B n w, ?_⟩
  rw [closedShapiroRestriction_π]
  apply congrArg (π.{0, u, u} A n)
  apply iCycles_injective
  rw [cochainOfMappedCocycle, iCycles_cocycleOfClosed]
  exact restrict_extend H hH A n c

end ContinuousCohomology
