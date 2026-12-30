/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity

/-!
# Iterated residual quotients

For nested formations, taking the two maximal quotients in turn amounts
to taking the maximal quotient for the smaller formation.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hDC : ∀ {Q : Type u} [Group Q], D Q → C Q)

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hD in
/-- The kernel of a map of residual quotients is the smaller
formation's residual core in the source quotient. -/
theorem ker_residualQuotientMapOfClassInclusion :
    (residualQuotientMapOfClassInclusion (G := G) hDC).toMonoidHom.ker =
      proCResidualCore D (G ⧸ proCResidualCore C G) := by
  let q := ContinuousMonoidHom.quotientMk (proCResidualCore C G)
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hle : q.toMonoidHom.ker ≤ proCResidualCore D G := by
    rw [show q.toMonoidHom.ker = _ from QuotientGroup.ker_mk' (proCResidualCore C G)]
    exact proCResidualCore_antitone hDC
  rw [← map_proCResidualCore_eq_of_epimorphism hD q hs]
  ext y
  obtain ⟨x, rfl⟩ := hs y
  change QuotientGroup.mk' (proCResidualCore D G) x = 1 ↔
    x ∈ ((proCResidualCore D G).map q.toMonoidHom).comap q.toMonoidHom
  rw [Subgroup.comap_map_eq_self hle]
  exact QuotientGroup.eq_one_iff x

/-- The canonical isomorphism from the iterated quotient to the
quotient for the smaller formation. -/
def iteratedResidualQuotientEquiv :
    (G ⧸ proCResidualCore C G) ⧸ proCResidualCore D (G ⧸ proCResidualCore C G) ≃ₜ*
      G ⧸ proCResidualCore D G :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective _
    (residualQuotientMapOfClassInclusion_surjective hDC)
    (ker_residualQuotientMapOfClassInclusion hD hDC)

/-- On representatives the isomorphism simply drops the intermediate quotient. -/
@[simp]
theorem iteratedResidualQuotientEquiv_apply (x : G) :
    iteratedResidualQuotientEquiv hD hDC (QuotientGroup.mk' _
      (QuotientGroup.mk' (proCResidualCore C G) x)) =
      QuotientGroup.mk' (proCResidualCore D G) x :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk _
    (residualQuotientMapOfClassInclusion_surjective hDC)
    (ker_residualQuotientMapOfClassInclusion hD hDC)
    (QuotientGroup.mk' (proCResidualCore C G) x)

end ProCGroups.ProC
