/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.CoinducedMap

/-!
# The adjoint lift into relative coinduction

A continuous subgroup-linear map out of a restricted module
determines an ambient-linear map by evaluation on translates. The
completed scalar compatibility follows from the test on coefficients
and group elements.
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
  [Module (CGA R H) A]

namespace Coinduced

variable {R H A}

variable {P : Type*} [AddCommGroup P] [TopologicalSpace P]
  [Module (CGA R G) P] [ContinuousSMul (CGA R G) P]

attribute [local instance] restriction continuous_restriction

/-- The subgroup-equivariant function obtained by translating one vector. -/
def translated (f : P →L[CGA R H] A) (x : P) : Coinduced R H A := by
  let u : C(G, A) :=
    ⟨fun g ↦ f (completedGroupAlgebraOf R G g • x),
      f.continuous.comp ((continuous_completedGroupAlgebraOf R G).smul continuous_const)⟩
  refine ⟨GroupModule.Coinduced.ofMap u, ?_⟩
  intro h g
  change f (completedGroupAlgebraOf R G (h.val * g) • x) =
    completedGroupAlgebraOf R H h • f (completedGroupAlgebraOf R G g • x)
  rw [completedGroupAlgebraOf_mul, mul_smul, ← restriction_group R H P h, map_smul]

/-- Joint continuity of evaluation on translates gives continuity of the adjoint. -/
theorem continuous_translated (f : P →L[CGA R H] A) : Continuous (translated f) := by
  apply continuous_induced_rng.mpr
  apply GroupModule.Coinduced.continuous_of_uncurry
  exact f.continuous.comp
    (((continuous_completedGroupAlgebraOf R G).comp continuous_snd).smul continuous_fst)

/-- Sending each vector to its translated function is an additive homomorphism. -/
def translatedHom (f : P →L[CGA R H] A) : P →ₜ+ Coinduced R H A where
  toFun := translated f
  map_zero' := ext fun g ↦ (congrArg f (smul_zero (completedGroupAlgebraOf R G g))).trans
    (map_zero f)
  map_add' x y := ext fun g ↦ (congrArg f (smul_add (completedGroupAlgebraOf R G g) x y)).trans
    (map_add f _ _)
  continuous_toFun := continuous_translated f

variable [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology A]
  [ContinuousSMul (CGA R H) A]

/-- The coinduced lift of a subgroup-linear map. -/
def lift (f : P →L[CGA R H] A) : P →L[CGA R G] Coinduced R H A := by
  refine ofAddHom (translatedHom f) ?_ ?_
  · intro r x g
    change f (completedGroupAlgebraOf R G g • (algebraMap R (CGA R G) r • x)) =
      algebraMap R (CGA R H) r • f (completedGroupAlgebraOf R G g • x)
    rw [← mul_smul, ← Algebra.commutes, mul_smul, ← restriction_coeff R H P r, map_smul]
  · intro g x k
    change f (completedGroupAlgebraOf R G k • (completedGroupAlgebraOf R G g • x)) =
      f (completedGroupAlgebraOf R G (k * g) • x)
    rw [completedGroupAlgebraOf_mul, mul_smul]

/-- The adjoint lift evaluates on a translate. -/
theorem value_lift (f : P →L[CGA R H] A) (x : P) (g : G) :
    value (lift f x) g = f (completedGroupAlgebraOf R G g • x) := rfl

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
