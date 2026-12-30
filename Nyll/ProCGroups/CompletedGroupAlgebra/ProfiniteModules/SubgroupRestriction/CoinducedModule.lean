/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CommutingActions
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.CoefficientAction

/-!
# Completed algebra action on discrete coinduced modules

The discrete module of subgroup-equivariant functions inherits a
continuous action of the completed group algebra. This uses the
extension theorem for commuting continuous actions of the ambient
group and the coefficient ring.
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

/-- The ambient completed group algebra acts on coinduced discrete coefficients. -/
instance : Module (CGA R G) (Coinduced R H A) :=
  (existsUnique_discrete (R := R) (G := G) (M := Coinduced R H A)).exists.choose

/-- The completed action extends the pointwise scalars and translations. -/
theorem extends_action :
    IsContinuousExtension R G (Coinduced R H A) inferInstance :=
  (existsUnique_discrete (R := R) (G := G) (M := Coinduced R H A)).exists.choose_spec

instance : ContinuousSMul (CGA R G) (Coinduced R H A) :=
  (extends_action (R := R) (H := H) (A := A)).1

/-- Coefficients in the completed group algebra act pointwise. -/
theorem value_algebraMap (f : Coinduced R H A) (r : R) (g : G) :
    value (algebraMap R (CGA R G) r • f) g = algebraMap R (CGA R H) r • value f g :=
  congrArg (fun v : Coinduced R H A ↦ value v g)
    ((extends_action (R := R) (H := H) (A := A)).2.1 r f)

/-- Group-like elements act by right translation of the argument. -/
theorem value_group (f : Coinduced R H A) (g k : G) :
    value (completedGroupAlgebraOf R G g • f) k = value f (k * g) :=
  congrArg (fun v : Coinduced R H A ↦ value v k)
    ((extends_action (R := R) (H := H) (A := A)).2.2 g f)

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
