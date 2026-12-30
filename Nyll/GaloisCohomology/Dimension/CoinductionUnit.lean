/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.SubgroupCoinduction

/-!
# Coinduction after restriction

The orbit map gives a morphism from the ambient module to the coinduction
of its restriction, compatible with enlarging the subgroup.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (H : Subgroup G) (A : TopRep.{u} ℤ G)

/-- The ambient module of functions satisfying left H-equivariance. -/
abbrev coinducedRestriction : TopRep.{u} ℤ G := subgroupCoinduced H (res H.subtype A)

/-- The unit of restriction and coinduction for discrete continuous coefficients. -/
def coinductionUnit [DiscreteTopology A] (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    A ⟶ coinducedRestriction H A := by
  let f (a : A) : coinducedRestriction H A :=
    ⟨⟨fun g ↦ A.ρ g a, hA.comp (continuous_id.prodMk continuous_const)⟩, fun h g ↦
      congrArg (fun t : A →L[ℤ] A ↦ t a) (map_mul A.ρ (h : G) g)⟩
  let t : ContIntertwiningMap A.ρ (coinducedRestriction H A).ρ :=
    { toFun := f
      map_add' := fun x y ↦ Subtype.ext (ContinuousMap.ext fun g ↦ map_add (A.ρ g) x y)
      map_smul' := fun r x ↦ Subtype.ext (ContinuousMap.ext fun g ↦ (A.ρ g).map_smul r x)
      cont := continuous_of_discreteTopology
      isIntertwining' := fun g ↦ by
        apply ContinuousLinearMap.ext
        intro a
        exact Subtype.ext (ContinuousMap.ext fun k ↦
          (congrArg (fun t : A →L[ℤ] A ↦ t a) (map_mul A.ρ k g)).symm) }
  exact ConcreteCategory.ofHom (C := TopRep ℤ G) t

/-- The unit sends a vector to its orbit map. -/
theorem coinductionUnit_apply [DiscreteTopology A] (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (a : A) (g : G) : (coinductionUnit H A hA a).val g = A.ρ g a := rfl

variable {H} {K : Subgroup G}

/-- More equivariance gives a smaller coinduced coefficient module. -/
def coinducedInclusion (h : H ≤ K) : coinducedRestriction K A ⟶ coinducedRestriction H A := by
  let f (v : coinducedRestriction K A) : coinducedRestriction H A :=
    ⟨v.val, fun x g ↦ v.property (Subgroup.inclusion h x) g⟩
  let t : ContIntertwiningMap (coinducedRestriction K A).ρ (coinducedRestriction H A).ρ :=
    { toFun := f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtypeVal.subtype_mk _
      isIntertwining' := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
  exact ConcreteCategory.ofHom (C := TopRep ℤ G) t

/-- Inclusion does not change any values. -/
theorem coinducedInclusion_apply (h : H ≤ K) (v : coinducedRestriction K A) :
    (coinducedInclusion A h v).val = v.val := rfl

/-- The change of subgroup is injective on coinduced coefficients. -/
theorem coinducedInclusion_injective (h : H ≤ K) : Function.Injective (coinducedInclusion A h) :=
  fun _ _ he ↦ Subtype.ext (congrArg (fun v : coinducedRestriction H A ↦ v.val) he)

/-- Compatibility of orbit maps with change of subgroup. -/
theorem coinductionUnit_inclusion [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (h : H ≤ K) :
    coinductionUnit K A hA ≫ coinducedInclusion A h = coinductionUnit H A hA := by
  apply ConcreteCategory.hom_ext
  intro a
  rfl

end TopRep
