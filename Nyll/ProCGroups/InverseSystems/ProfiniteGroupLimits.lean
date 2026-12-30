/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Elements of categorical inverse limits of profinite groups

We work with arbitrary small indexing categories. The canonical
projections identify the categorical limit with compatible families,
and maps induced by natural transformations act coordinatewise.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.InverseSystems.ProfiniteGroupLimits

open CategoryTheory Limits

universe u v

variable {J : Type u} [SmallCategory J]

/-- Package the limits of individual diagrams for the categorical limit
functor. -/
scoped instance : HasLimitsOfShape J ProfiniteGrp.{max u v} where
  has_limit F := ProfiniteGrp.instHasLimit F

variable (F : J ⥤ ProfiniteGrp.{max u v})

/-- Canonical comparison with the group of compatible families. -/
def familyIso : limit F ≅ ProfiniteGrp.limit F :=
  limit.isoLimitCone ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩

theorem familyIso_hom_apply (x : ↥(limit F)) (j : J) :
    ((familyIso F).hom x).val j = limit.π F j x :=
  ConcreteCategory.congr_hom (limit.isoLimitCone_hom_π
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩ j) x

theorem familyIso_inv_apply (x : ProfiniteGrp.limit F) (j : J) :
    limit.π F j ((familyIso F).inv x) = x.val j :=
  ConcreteCategory.congr_hom (limit.isoLimitCone_inv_π
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩ j) x

/-- Projections of the categorical limit separate points. -/
theorem eq_of_proj_eq {x y : ↥(limit F)} (h : ∀ j, limit.π F j x = limit.π F j y) : x = y := by
  have he : (familyIso F).hom x = (familyIso F).hom y := by
    apply ProfiniteGrp.limit_ext F
    intro j
    rw [familyIso_hom_apply, familyIso_hom_apply, h]
  exact ((familyIso F).hom_inv_id_apply x).symm.trans
    ((congrArg (familyIso F).inv he).trans ((familyIso F).hom_inv_id_apply y))

/-- A compatible family comes from an element of the categorical limit. -/
theorem exists_of_compatible (x : ∀ i, F.obj i)
    (hx : ∀ ⦃i j : J⦄ (f : i ⟶ j), F.map f (x i) = x j) :
    ∃ a : ↥(limit F), ∀ j, limit.π F j a = x j :=
  ⟨(familyIso F).inv ⟨x, hx⟩, familyIso_inv_apply F ⟨x, hx⟩⟩

variable {F} {G : J ⥤ ProfiniteGrp.{max u v}} (α : F ⟶ G)

/-- The map on inverse limits acts componentwise. -/
theorem proj_lim_map (j : J) (x : ↥(limit F)) :
    limit.π G j (lim.map α x) = α.app j (limit.π F j x) :=
  ConcreteCategory.congr_hom (limit.map_π α j) x

/-- Injectivity of the components gives injectivity on limits even
without any cofilteredness assumption. -/
theorem lim_map_injective (h : ∀ j, Function.Injective (α.app j)) :
    Function.Injective (lim.map α) := by
  intro x y he
  apply eq_of_proj_eq F
  intro j
  apply h j
  rw [← proj_lim_map, ← proj_lim_map, he]

end ProCGroups.InverseSystems.ProfiniteGroupLimits
