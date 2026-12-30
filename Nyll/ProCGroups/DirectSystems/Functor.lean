/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Representatives
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Abelian direct systems and the direct limit functor

An abelian direct system is a functor from the index preorder. A morphism
of systems is a natural transformation. We construct the functor using
the same direct limit and stage maps as in the elementwise arguments.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open CategoryTheory AddCommGroup.DirectLimit

universe u v

variable {I : Type u} [Preorder I] {A B : I ⥤ AddCommGrpCat.{v}}

/-- The homomorphisms of a diagram viewed as a direct system. -/
def transition (A : I ⥤ AddCommGrpCat.{v}) (i j : I) (h : i ≤ j) :
    A.obj i →+ A.obj j := (A.map (homOfLE h)).hom

instance (A : I ⥤ AddCommGrpCat.{v}) :
    DirectedSystem (fun i ↦ A.obj i) (transition A · · ·) where
  map_self i x := by
    change (A.map (𝟙 i)).hom x = x
    rw [A.map_id, AddCommGrpCat.hom_id]
    rfl
  map_map k j i hij hjk x := by
    change (A.map (homOfLE hij) ≫ A.map (homOfLE hjk)).hom x = _
    rw [← A.map_comp, homOfLE_comp]
    rfl

/-- Naturality in terms of the underlying additive homomorphisms. -/
theorem transition_naturality (g : A ⟶ B) (i j : I) (h : i ≤ j) :
    (g.app j).hom.comp (transition A i j h) = (transition B i j h).comp (g.app i).hom :=
  congrArg AddCommGrpCat.Hom.hom (g.naturality (homOfLE h))

variable [DecidableEq I]

/-- The direct limit of the individual abelian groups, functorially in
the diagram. -/
def directLimitFunctor (I : Type u) [Preorder I] [DecidableEq I] :
    (I ⥤ AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{max u v} where
  obj A := AddCommGrpCat.of (AddCommGroup.DirectLimit _ (transition A))
  map g := AddCommGrpCat.ofHom (AddCommGroup.DirectLimit.map (fun i ↦ (g.app i).hom)
    (transition_naturality g))
  map_id A := AddCommGrpCat.hom_ext (map_id (f := transition A))
  map_comp g h := AddCommGrpCat.hom_ext (map_comp (fun i ↦ (g.app i).hom)
    (fun i ↦ (h.app i).hom) (transition_naturality g) (transition_naturality h)).symm

/-- On representatives, the induced map applies the corresponding
component of the morphism of systems. -/
theorem directLimitFunctor_map_of (g : A ⟶ B) (i : I) (x : A.obj i) :
    (directLimitFunctor I).map g (of _ (transition A) i x) =
      of _ (transition B) i (g.app i x) :=
  map_apply_of (fun j ↦ (g.app j).hom) (transition_naturality g) x

end ProCGroups.DirectSystems
