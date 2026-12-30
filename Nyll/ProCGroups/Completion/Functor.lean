/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Map

/-!
# The completion functor on abstract groups
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open CategoryTheory FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hV : C.Variety)

/-- **Ribes–Zalesskii, Lemma 3.2.3.** For a variety of finite groups,
pro-\(C\) completion is a functor on abstract groups. -/
def completionFunctor : GrpCat.{u} ⥤ ProCGrp C :=
  let hC := variety_formation hV C.isomClosed
  { obj := fun G ↦ proCCompletion C hC G
    map := fun f ↦ ConcreteCategory.ofHom (C := ProCGrp C)
      (completionMap hC f.hom (continuous_of_variety hC hV f.hom))
    map_id := fun G ↦ ProCGrp.hom_ext (completionMap_id hC G)
    map_comp := fun f g ↦ ProCGrp.hom_ext (completionMap_comp hC g.hom f.hom
      (continuous_of_variety hC hV g.hom) (continuous_of_variety hC hV f.hom)) }

/-- Forget the topology of a pro-\(C\) group. -/
def abstractGroupFunctor (C : FiniteGroupClass.{u}) : ProCGrp C ⥤ GrpCat.{u} :=
  (proCObjectProperty C).ι ⋙ forget₂ ProfiniteGrp GrpCat

/-- Every abstract group maps naturally to the underlying abstract
group of its pro-\(C\) completion. -/
def completionUnit : 𝟭 GrpCat.{u} ⟶ completionFunctor hV ⋙ abstractGroupFunctor C where
  app G := GrpCat.ofHom (canonicalHom (variety_formation hV C.isomClosed) G)
  naturality := by
    intro G H f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    let hC := variety_formation hV C.isomClosed
    exact (completionMap_apply hC f.hom (continuous_of_variety hC hV f.hom) x).symm

end ProCGroups.Completion
