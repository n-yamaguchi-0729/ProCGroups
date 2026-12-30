/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedFunctions
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.SubgroupRestriction.Restriction

/-!
# Relative coinduced functions

The subgroup-equivariant continuous functions form an additive
subgroup of the space of all continuous functions on the ambient
group. Right translations preserve the subgroup condition.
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

/-- The subgroup of left-equivariant functions. -/
def equivariantFunctions : AddSubgroup (GroupModule.Coinduced G A) where
  carrier := {f | ∀ (h : H) (g : G),
    f.toMap (h.val * g) = completedGroupAlgebraOf R H h • f.toMap g}
  zero_mem' := fun _ _ ↦ (smul_zero _).symm
  add_mem' := fun {f k} hf hk h g ↦ (congrArg₂ (· + ·) (hf h g) (hk h g)).trans
    (smul_add _ (f.toMap g) (k.toMap g)).symm
  neg_mem' := fun {f} hf h g ↦ (congrArg Neg.neg (hf h g)).trans
    (smul_neg _ (f.toMap g)).symm

/-- Coinduction with the compact-open topology on equivariant functions. -/
abbrev Coinduced := ↥(equivariantFunctions R H A)

namespace Coinduced

variable {R H A}

/-- Evaluation of a coinduced vector. -/
def value (f : Coinduced R H A) (g : G) : A := f.val.toMap g

/-- Values determine coinduced vectors. -/
theorem ext {f k : Coinduced R H A} (h : ∀ g, value f g = value k g) : f = k :=
  Subtype.ext (GroupModule.Coinduced.ext h)

/-- Equivariance under subgroup translation. -/
theorem value_mul (f : Coinduced R H A) (h : H) (g : G) :
    value f (h.val * g) = completedGroupAlgebraOf R H h • value f g := f.property h g

/-- Right translation defines the ambient action. -/
instance : DistribMulAction G (Coinduced R H A) where
  smul g f := ⟨g • f.val, fun h x ↦ (congrArg f.val.toMap (mul_assoc h.val x g)).trans
    (f.property h (x * g))⟩
  one_smul f := Subtype.ext (one_smul G f.val)
  mul_smul g k f := Subtype.ext (mul_smul g k f.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g f k := Subtype.ext (smul_add g f.val k.val)

/-- The ambient action translates the argument on the right. -/
theorem value_smul (f : Coinduced R H A) (g k : G) : value (g • f) k = value f (k * g) :=
  rfl

/-- Joint continuity of the translation action. -/
instance [LocallyCompactSpace G] : ContinuousSMul G (Coinduced R H A) :=
  ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

end Coinduced

end CompletedGroupAlgebra.SubgroupAction
