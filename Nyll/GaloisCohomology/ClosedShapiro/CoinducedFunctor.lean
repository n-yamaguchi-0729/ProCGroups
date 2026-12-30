/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.SubgroupCoinduction

/-!
# Functoriality of continuous coinduction

Postcomposition with a coefficient morphism defines a morphism of
coinduced representations. Evaluation is a natural transformation
from restriction after coinduction to the identity.
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) {A B : TopRep.{u} ℤ H}

/-- Postcompose a coinduced function by a coefficient morphism. -/
def subgroupCoinducedMap (φ : A ⟶ B) : subgroupCoinduced H A ⟶ subgroupCoinduced H B := by
  let : Module ℤ C(G, A) := ContinuousMap.module
  let : Module ℤ C(G, B) := ContinuousMap.module
  let P := ContRepresentation.coindV (subtype H) A.ρ
  let Q := ContRepresentation.coindV (subtype H) B.ρ
  let : Module ℤ P := P.module
  let : Module ℤ Q := Q.module
  let F := ContinuousLinearMap.compLeftContinuous ℤ G φ.hom.toContinuousLinearMap
  let f : P →L[ℤ] Q := (F.comp P.subtypeL).codRestrict Q fun v h g ↦ by
    change φ.hom (v.val (subtype H h * g)) = B.ρ h (φ.hom (v.val g))
    rw [v.property h g, φ.hom.isIntertwining]
  let t : ContIntertwiningMap (subgroupCoinduced H A).ρ (subgroupCoinduced H B).ρ :=
    { toContinuousLinearMap := f
      isIntertwining' := fun _ ↦ by
        apply ContinuousLinearMap.ext
        intro v
        exact subgroupCoinduced_ext H B fun _ ↦ rfl }
  exact ConcreteCategory.ofHom (C := TopRep ℤ G) t

/-- Values of the induced morphism. -/
theorem subgroupCoinducedMap_apply (φ : A ⟶ B) (v : subgroupCoinduced H A) (g : G) :
    subgroupCoinducedValue H B g (subgroupCoinducedMap H φ v) =
      φ (subgroupCoinducedValue H A g v) := rfl

/-- Coinduction as a functor of topological representations. -/
def subgroupCoinduction : TopRep.{u} ℤ H ⥤ TopRep.{u} ℤ G where
  obj := subgroupCoinduced H
  map := subgroupCoinducedMap H
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro v
    exact subgroupCoinduced_ext H A fun _ ↦ rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro v
    exact subgroupCoinduced_ext H _ fun _ ↦ rfl

/-- Evaluation at one is natural with respect to coefficient morphisms. -/
theorem subgroupCoinducedEval_natural (φ : A ⟶ B) :
    (resFunctor H.subtype).map (subgroupCoinducedMap H φ) ≫ subgroupCoinducedEval H B =
      subgroupCoinducedEval H A ≫ φ := by
  apply ConcreteCategory.hom_ext
  intro v
  rfl

/-- A coefficient embedding induces an embedding on coinduced carriers. -/
theorem subgroupCoinducedMap_injective (φ : A ⟶ B) (hφ : Function.Injective φ) :
    Function.Injective (subgroupCoinducedMap H φ) := by
  intro v w h
  exact subgroupCoinduced_ext H A fun g ↦ hφ (congrArg (subgroupCoinducedValue H B g) h)

end TopRep
