/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Functor

/-!
# The completion–forgetful adjunction

For a variety the abstract group underlying any pro-C group represents
continuous maps out of the pro-C completion.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open CategoryTheory FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} (hV : C.Variety)

/-- The bijection obtained by restricting along the canonical map
into the completion. -/
def completionHomEquiv (G : GrpCat.{u}) (P : ProCGrp C) :
    ((completionFunctor hV).obj G ⟶ P) ≃ (G ⟶ (abstractGroupFunctor C).obj P) := by
  let hC := variety_formation hV C.isomClosed
  refine Equiv.ofBijective
    (fun f ↦ (completionUnit hV).app G ≫ (abstractGroupFunctor C).map f) ⟨?_, ?_⟩
  · intro f g he
    apply ProCGrp.hom_ext
    apply hom_ext hC
    intro x
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom he) x
  · intro f
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have hu := proCCompletion_isProCCompletion C hC
      (Hereditary.of_subgroupClosed_isomClosed hV.subgroupClosed C.isomClosed) G
    let g : G →ₜ* P := ⟨f.hom, continuous_of_discreteTopology⟩
    refine ⟨ConcreteCategory.ofHom (C := ProCGrp C) (hu.lift P.property g), ?_⟩
    apply GrpCat.hom_ext
    exact congrArg ContinuousMonoidHom.toMonoidHom (hu.lift_spec P.property g)

/-- Pro-\(C\) completion is left adjoint to forgetting the topology. -/
def completionAdjunction : completionFunctor hV ⊣ abstractGroupFunctor C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := completionHomEquiv hV
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply (completionHomEquiv hV X' Y).injective
        rw [Equiv.apply_symm_apply]
        change f ≫ g = (completionUnit hV).app X' ≫ (abstractGroupFunctor C).map _
        rw [Functor.map_comp, ← Category.assoc]
        have hn := (completionUnit hV).naturality f
        change f ≫ (completionUnit hV).app X =
          (completionUnit hV).app X' ≫ (abstractGroupFunctor C).map _ at hn
        rw [← hn, Category.assoc]
        exact congrArg (f ≫ ·) ((completionHomEquiv hV X Y).apply_symm_apply g).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        change (completionUnit hV).app X ≫ (abstractGroupFunctor C).map (f ≫ g) =
          ((completionUnit hV).app X ≫ (abstractGroupFunctor C).map f) ≫ _
        rw [Functor.map_comp, Category.assoc] }

end ProCGroups.Completion
