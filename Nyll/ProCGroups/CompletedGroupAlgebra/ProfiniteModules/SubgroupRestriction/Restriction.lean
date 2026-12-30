/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.ModuleMorphisms

/-!
# Restriction of a completed group algebra module

Use the continuous algebra map induced by the subgroup inclusion.
The restricted action agrees with the original action on the
coefficients and on the elements of the subgroup.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra.SubgroupAction

open GroupAction

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G)

local notation "CGA" => CompletedGroupAlgebraCarrier

variable (P : Type*) [AddCommGroup P] [Module (CGA R G) P]

/-- Restriction along the completed algebra homomorphism attached to a subgroup. -/
@[instance_reducible]
def restriction : Module (CGA R H) P :=
  Module.compHom P (completedGroupAlgebraMap H R H.subtype continuous_subtypeVal)

attribute [local instance] restriction

/-- Formula for the restricted action. -/
theorem restriction_smul (a : (CGA R H)) (x : P) :
    a • x = completedGroupAlgebraMap H R H.subtype continuous_subtypeVal a • x := rfl

/-- The restricted action of the coefficient ring agrees with the original one. -/
theorem restriction_coeff (r : R) (x : P) :
    algebraMap R (CGA R H) r • x = algebraMap R (CGA R G) r • x :=
  congrArg (fun a : (CGA R G) ↦ a • x)
    ((completedGroupAlgebraMapAlgHom H R H.subtype continuous_subtypeVal).commutes r)

/-- A subgroup element acts as the corresponding ambient group element. -/
theorem restriction_group (h : H) (x : P) :
    completedGroupAlgebraOf R H h • x = completedGroupAlgebraOf R G h.val • x :=
  congrArg (fun a : (CGA R G) ↦ a • x)
    (completedGroupAlgebraMap_of R H H.subtype continuous_subtypeVal h)

variable [TopologicalSpace P] [ContinuousSMul (CGA R G) P]

/-- Restriction preserves joint continuity of scalar multiplication. -/
theorem continuous_restriction : ContinuousSMul (CGA R H) P :=
  ⟨((continuous_completedGroupAlgebraMap R H H.subtype continuous_subtypeVal).comp
    continuous_fst).smul continuous_snd⟩

attribute [local instance] continuous_restriction

variable {P} {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module (CGA R H) A]
  [T2Space A] [ContinuousSMul (CGA R H) A]

/-- A map from a restricted module is linear precisely when it respects
coefficients and intertwines the subgroup action. -/
theorem linear_iff (f : P →ₜ+ A) :
    (∀ a : (CGA R H), ∀ x : P, f (a • x) = a • f x) ↔
      (∀ r : R, ∀ x : P, f (algebraMap R (CGA R G) r • x) = algebraMap R (CGA R H) r • f x) ∧
      ∀ h : H, ∀ x : P, f (completedGroupAlgebraOf R G h.val • x) =
        completedGroupAlgebraOf R H h • f x := by
  rw [GroupAction.linear_iff (R := R) (G := H) f]
  simp only [restriction_coeff, restriction_group]

end CompletedGroupAlgebra.SubgroupAction
