/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.EquivariantFunctions

/-!
# Coefficients on relative coinduction

The coefficient ring acts pointwise because its image is central in
the completed subgroup algebra. This action is jointly continuous
and commutes with right translations.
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

/-- Multiply a coinduced vector pointwise by a coefficient. -/
def scale (r : R) (f : Coinduced R H A) : Coinduced R H A := by
  let v : C(G, A) := ⟨fun g ↦ algebraMap R (CGA R H) r • value f g,
    continuous_const.smul f.val.toMap.continuous⟩
  refine ⟨GroupModule.Coinduced.ofMap v, ?_⟩
  intro h g
  change algebraMap R (CGA R H) r • value f (h.val * g) =
    completedGroupAlgebraOf R H h • (algebraMap R (CGA R H) r • value f g)
  rw [value_mul, ← mul_smul, ← mul_smul, Algebra.commutes]

/-- Pointwise coefficient action. -/
instance : Module R (Coinduced R H A) where
  smul := scale
  one_smul f := ext fun g ↦ by
    change algebraMap R (CGA R H) 1 • value f g = value f g
    rw [map_one, one_smul]
  mul_smul r s f := ext fun g ↦ by
    change algebraMap R (CGA R H) (r * s) • value f g =
      algebraMap R (CGA R H) r • (algebraMap R (CGA R H) s • value f g)
    rw [map_mul, mul_smul]
  smul_zero r := ext fun _ ↦ smul_zero (algebraMap R (CGA R H) r)
  smul_add r f k := ext fun g ↦ smul_add (algebraMap R (CGA R H) r) (value f g) (value k g)
  add_smul r s f := ext fun g ↦ by
    change algebraMap R (CGA R H) (r + s) • value f g =
      algebraMap R (CGA R H) r • value f g + algebraMap R (CGA R H) s • value f g
    rw [map_add, add_smul]
  zero_smul f := ext fun g ↦ by
    change algebraMap R (CGA R H) 0 • value f g = 0
    rw [map_zero, zero_smul]

/-- Evaluation of the coefficient action. -/
theorem value_coeff (f : Coinduced R H A) (r : R) (g : G) :
    value (r • f) g = algebraMap R (CGA R H) r • value f g := rfl

instance : SMulCommClass G R (Coinduced R H A) where
  smul_comm _ _ _ := ext fun _ ↦ rfl

instance [LocallyCompactSpace G] : ContinuousSMul R (Coinduced R H A) := by
  constructor
  apply continuous_induced_rng.mpr
  apply GroupModule.Coinduced.continuous_of_uncurry
  exact ((continuous_algebraMap R (CGA R H)).comp continuous_fst.fst).smul
    (continuous_eval.comp
      ((GroupModule.Coinduced.continuous_toMap.comp
        (continuous_subtypeVal.comp continuous_fst.snd)).prodMk continuous_snd))

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
