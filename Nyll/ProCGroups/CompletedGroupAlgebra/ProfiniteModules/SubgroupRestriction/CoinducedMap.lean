/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.CoinducedModule

/-!
# Maps between coinduced completed modules

Maps into coinduced modules are linear over the completed algebra if
they respect coefficients and translations. In particular every
linear coefficient morphism acts by postcomposition.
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

/-- Construct a continuous linear map into a coinduced module from its
coefficient and translation identities. -/
def ofAddHom {P : Type*} [AddCommGroup P] [TopologicalSpace P] [Module (CGA R G) P]
    [ContinuousSMul (CGA R G) P] (f : P →ₜ+ Coinduced R H A)
    (hc : ∀ (r : R) (x : P) (g : G), value (f (algebraMap R (CGA R G) r • x)) g =
      algebraMap R (CGA R H) r • value (f x) g)
    (hg : ∀ (g : G) (x : P) (k : G), value (f (completedGroupAlgebraOf R G g • x)) k =
      value (f x) (k * g)) : P →L[CGA R G] Coinduced R H A where
  toFun := f
  map_add' := map_add f
  map_smul' := (GroupAction.linear_iff (R := R) (G := G) f).mpr
    ⟨fun r x ↦ ext fun g ↦ (hc r x g).trans (value_algebraMap (f x) r g).symm,
      fun g x ↦ ext fun k ↦ (hg g x k).trans (value_group (f x) g k).symm⟩
  cont := f.continuous

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [Module (CGA R H) B] [ContinuousSMul (CGA R H) B] [DiscreteTopology B]

/-- Postcomposition with a continuous subgroup-linear map. -/
def map (p : B →L[CGA R H] A) : Coinduced R H B →L[CGA R G] Coinduced R H A := by
  let F (v : Coinduced R H B) : Coinduced R H A :=
    ⟨GroupModule.Coinduced.ofMap ⟨fun g ↦ p (value v g),
      p.continuous.comp v.val.toMap.continuous⟩,
      fun h g ↦ (congrArg p (value_mul v h g)).trans (map_smul p _ _)⟩
  let f : Coinduced R H B →ₜ+ Coinduced R H A :=
    { toFun := F
      map_zero' := ext fun _ ↦ map_zero p
      map_add' := fun v w ↦ ext fun g ↦ map_add p (value v g) (value w g)
      continuous_toFun := continuous_of_discreteTopology }
  exact ofAddHom f
    (fun r v g ↦ (congrArg p (value_algebraMap v r g)).trans (map_smul p _ _))
    (fun g v k ↦ congrArg p (value_group v g k))

/-- The coinduced map acts pointwise. -/
theorem value_map (p : B →L[CGA R H] A) (v : Coinduced R H B) (g : G) :
    value (map p v) g = p (value v g) := rfl

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
