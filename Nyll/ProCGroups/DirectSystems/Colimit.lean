/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Functor

/-!
# Compatibility of elementwise and categorical direct limits

We construct a colimit cocone on the explicit direct limit, and show
that the comparison with the categorical colimit is natural.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.DirectSystems

open CategoryTheory Limits AddCommGroup.DirectLimit

universe u

variable {I : Type u} [Preorder I] [DecidableEq I] (A : I ⥤ AddCommGrpCat.{u})

/-- Canonical cocone with point the abelian direct limit. -/
def directLimitCocone : Cocone A where
  pt := (directLimitFunctor I).obj A
  ι :=
    { app := fun i ↦ AddCommGrpCat.ofHom (of _ (transition A) i)
      naturality := fun _ _ g ↦ AddCommGrpCat.ext fun x ↦
        of_f (f := transition A) (leOfHom g) x }

/-- The comparison morphism supplied by the additive universal property. -/
def directLimitDesc (s : Cocone A) : (directLimitCocone A).pt ⟶ s.pt :=
  AddCommGrpCat.ofHom (lift _ (transition A) s.pt (fun i ↦ (s.ι.app i).hom)
    fun _ _ h x ↦ s.w_apply (homOfLE h) x)

theorem directLimitDesc_fac (s : Cocone A) (i : I) :
    (directLimitCocone A).ι.app i ≫ directLimitDesc A s = s.ι.app i :=
  AddCommGrpCat.ext (lift_of (f := transition A) s.pt (fun j ↦ (s.ι.app j).hom)
    (fun _ _ h x ↦ s.w_apply (homOfLE h) x) i)

/-- The universal property as a categorical colimit. -/
def directLimitColimit : ColimitCocone A where
  cocone := directLimitCocone A
  isColimit :=
    { desc := directLimitDesc A
      fac := directLimitDesc_fac A
      uniq := fun s m hm ↦ by
        apply AddCommGrpCat.hom_ext
        apply AddCommGroup.DirectLimit.hom_ext (f := transition A)
        intro i
        exact congrArg AddCommGrpCat.Hom.hom
          ((hm i).trans (directLimitDesc_fac A s i).symm) }

/-- The comparison with Mathlib's categorical colimit is natural in the
direct system. -/
def colimIsoDirectLimitFunctor (I : Type u) [Preorder I] [DecidableEq I] :
    colim ≅ directLimitFunctor.{u, u} I :=
  NatIso.ofComponents (fun A ↦ colimit.isoColimitCocone (directLimitColimit A)) <| by
    intro A B g
    apply colimit.hom_ext
    intro i
    erw [colimit.ι_map_assoc, colimit.isoColimitCocone_ι_hom,
      colimit.isoColimitCocone_ι_hom_assoc]
    exact AddCommGrpCat.ext fun x ↦ (directLimitFunctor_map_of g i x).symm

end ProCGroups.DirectSystems
