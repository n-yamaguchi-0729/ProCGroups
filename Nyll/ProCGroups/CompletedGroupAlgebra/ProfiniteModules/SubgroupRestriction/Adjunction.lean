/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.AdjointLift

/-!
# Restriction and discrete coinduction

Evaluation at one is the inverse of the translated-function lift.
The adjunction is expressed using the continuous linear morphisms
over the two completed group algebras.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra.SubgroupAction

open GroupAction

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G)

local notation "CGA" => CompletedGroupAlgebraCarrier

variable (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [Module (CGA R H) A] [ContinuousSMul (CGA R H) A]

namespace Coinduced

variable {R H A}

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]

variable {P : Type*} [AddCommGroup P] [TopologicalSpace P]
  [Module (CGA R G) P] [ContinuousSMul (CGA R G) P]

attribute [local instance] restriction continuous_restriction

/-- Evaluate a morphism into coinduction at one, as an additive map. -/
def evaluateHom (F : P →L[CGA R G] Coinduced R H A) : P →ₜ+ A where
  toFun x := value (F x) 1
  map_zero' := congrArg (fun v : Coinduced R H A ↦ value v 1) (map_zero F)
  map_add' x y := congrArg (fun v : Coinduced R H A ↦ value v 1) (map_add F x y)
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun v : Coinduced R H A ↦ value v 1)).comp F.continuous

/-- Evaluation at one is subgroup-linear. -/
def evaluate (F : P →L[CGA R G] Coinduced R H A) : P →L[CGA R H] A := by
  let f := evaluateHom F
  refine ⟨⟨f.toAddMonoidHom, (SubgroupAction.linear_iff R H f).mpr ?_⟩, f.continuous⟩
  constructor
  · intro r x
    change value (F (algebraMap R (CGA R G) r • x)) 1 =
      algebraMap R (CGA R H) r • value (F x) 1
    rw [map_smul, value_algebraMap]
  · intro h x
    change value (F (completedGroupAlgebraOf R G h.val • x)) 1 =
      completedGroupAlgebraOf R H h • value (F x) 1
    rw [map_smul, value_group, one_mul, ← value_mul, mul_one]

/-- Evaluation recovers the subgroup morphism. -/
theorem evaluate_lift (f : P →L[CGA R H] A) : evaluate (lift f) = f := by
  apply ContinuousLinearMap.ext
  intro x
  change value (lift f x) 1 = f x
  rw [value_lift, completedGroupAlgebraOf_one, one_smul]

/-- Translating the evaluation recovers the ambient morphism. -/
theorem lift_evaluate (F : P →L[CGA R G] Coinduced R H A) : lift (evaluate F) = F := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext
  intro g
  rw [value_lift]
  change value (F (completedGroupAlgebraOf R G g • x)) 1 = value (F x) g
  rw [map_smul, value_group, one_mul]

/-- Adjunction between restriction and continuous discrete coinduction. -/
def homEquiv : (P →L[CGA R G] Coinduced R H A) ≃+ (P →L[CGA R H] A) where
  toFun := evaluate
  invFun := lift
  left_inv := lift_evaluate
  right_inv := evaluate_lift
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
