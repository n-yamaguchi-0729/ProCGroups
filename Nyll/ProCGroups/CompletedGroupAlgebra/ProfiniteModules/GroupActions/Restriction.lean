/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.UniversalProperty.CompletedAlgebraLift

/-!
# Restriction from the completed group algebra

A module over the completed group algebra carries a group action and a
commuting coefficient action. Both are continuous for a continuous module
(Ribes–Zalesskii, Proposition 5.3.6(a)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupAction

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (R G) in
/-- The canonical homomorphism of the group into the multiplicative
monoid of the completed group algebra. -/
def groupLike : G →* CompletedGroupAlgebraCarrier R G where
  toFun := completedGroupAlgebraOf R G
  map_one' := completedGroupAlgebraOf_one R G
  map_mul' := completedGroupAlgebraOf_mul R G

variable {M : Type*} [AddCommGroup M] [Module (CompletedGroupAlgebraCarrier R G) M]

variable (R G M)

/-- Restrict scalars to the group elements. -/
@[instance_reducible]
def restrict : DistribMulAction G M :=
  DistribMulAction.compHom M (groupLike R G)

/-- Restrict scalars to the coefficient ring. -/
@[instance_reducible]
def restrictCoeff : Module R M :=
  Module.compHom M (algebraMap R (CompletedGroupAlgebraCarrier R G))

/-- Restricting the two scalar actions gives commuting actions. -/
theorem restrict_comm :
    letI := restrict R G M
    letI := restrictCoeff R G M
    SMulCommClass G R M := by
  let _ := restrict R G M
  let _ := restrictCoeff R G M
  constructor
  intro g r x
  change groupLike R G g • (algebraMap R (CompletedGroupAlgebraCarrier R G) r • x) =
    algebraMap R (CompletedGroupAlgebraCarrier R G) r • (groupLike R G g • x)
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- The scalar tower for restriction to coefficients. -/
theorem restrictCoeff_tower :
    letI := restrictCoeff R G M
    IsScalarTower R (CompletedGroupAlgebraCarrier R G) M := by
  let _ := restrictCoeff R G M
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable [TopologicalSpace M] [ContinuousSMul (CompletedGroupAlgebraCarrier R G) M]

/-- Restriction to the group is continuous. -/
theorem continuous_restrict :
    letI := restrict R G M
    ContinuousSMul G M := by
  let _ := restrict R G M
  exact ⟨((continuous_completedGroupAlgebraOf R G).comp continuous_fst).smul continuous_snd⟩

/-- Restriction to the coefficient ring is continuous. -/
theorem continuous_restrictCoeff :
    letI := restrictCoeff R G M
    ContinuousSMul R M := by
  let _ := restrictCoeff R G M
  exact ⟨((continuous_algebraMap R (CompletedGroupAlgebraCarrier R G)).comp continuous_fst).smul
    continuous_snd⟩

end GroupAction

end CompletedGroupAlgebra
