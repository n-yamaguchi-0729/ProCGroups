/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.NontrivialBasis
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.ComparisonKernel

/-!
# Change of formation on a converging basis
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

variable {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hDC : ∀ {Q : Type u} [Group Q], D Q → C Q)

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hι hD hDC in
/-- A free group on a set converging to one descends to the same
basis in every subformation. -/
theorem residualQuotient :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := D) X (F ⧸ proCResidualCore D F)
      ((QuotientGroup.mk' _) ∘ ι) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have h := hι.onePoint.residualQuotient hD hDC
  exact (pointed_iff_converging h.map_base).mp h

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : X → G} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := D) X G κ)

/-- Canonical change of formation on a converging basis. -/
def changeFormation : F →ₜ* G :=
  hι.liftHom (hκ.hasOpenNormalBasisInClass.mono hDC) κ
    hκ.convergesToOneAlongOpenSubgroups hκ.generates_range

/-- The comparison preserves the marked generators. -/
@[simp]
theorem changeFormation_apply (x : X) : hι.changeFormation hDC hκ (ι x) = κ x :=
  hι.liftHom_apply _ _ _ _ x

/-- Change of formation is surjective on the free groups. -/
theorem changeFormation_surjective : Function.Surjective (hι.changeFormation hDC hκ) := by
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range _ hκ.generates_range
  rintro _ ⟨x, rfl⟩
  exact ⟨ι x, hι.changeFormation_apply hDC hκ x⟩

include hD in
/-- The smaller formation's residual core is the comparison kernel. -/
theorem ker_changeFormation :
    (hι.changeFormation hDC hκ).toMonoidHom.ker = proCResidualCore D F := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have he : hι.changeFormation hDC hκ = hι.onePoint.changeFormation hDC hκ.onePoint :=
    hι.hom_ext fun x ↦ (hι.changeFormation_apply hDC hκ x).trans
      (hι.onePoint.changeFormation_apply hDC hκ.onePoint (OnePoint.some x)).symm
  rw [he]
  exact hι.onePoint.ker_changeFormation hD hDC hκ.onePoint

/-- Marked isomorphism of the smaller free group with the residual quotient. -/
def residualQuotientEquiv : (F ⧸ proCResidualCore D F) ≃ₜ* G :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective (hι.changeFormation hDC hκ)
    (hι.changeFormation_surjective hDC hκ) (hι.ker_changeFormation hD hDC hκ)

/-- Evaluation of the quotient equivalence on representatives. -/
@[simp]
theorem residualQuotientEquiv_mk (g : F) :
    hι.residualQuotientEquiv hD hDC hκ (QuotientGroup.mk' _ g) =
      hι.changeFormation hDC hκ g :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk _ _ _ g

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
