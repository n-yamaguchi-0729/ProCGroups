/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroMap
public import Nyll.GaloisCohomology.ClosedShapiro.CochainReconstruction
public import Nyll.GaloisCohomology.Topology.ContinuousH0Naturality

/-!
# Degree-zero Shapiro evaluation

Under the invariant-vector identification of continuous cohomology
in degree zero, the map evaluates the invariant function at one.
Its injectivity follows from invariance under all translations.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
variable (H : Subgroup G) [LocallyCompactSpace H] (A : TopRep.{u} ℤ H)

/-- The degree-zero map evaluates an invariant vector at the identity. -/
theorem closedShapiroRestriction_zero_val
    (x : continuousCohomology.{0, u, u} 0 (subgroupCoinduced H A)) :
    ((zeroIso A).hom (closedShapiroRestriction H A 0 x)).val =
      subgroupCoinducedValue H A 1 ((zeroIso (subgroupCoinduced H A)).hom x).val := by
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (subgroupCoinduced H A) 0 x
  rw [closedShapiroRestriction_π, zeroIso_hom_π_val, zeroIso_hom_π_val, cochainOfMappedCocycle]
  exact ClosedShapiro.evaluate_restriction H A 0
    ((homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).iCycles 0 z) (fun _ ↦ 1)

/-- Degree-zero injectivity holds before any compactness assumptions. -/
theorem closedShapiroRestriction_injective_zero :
    Function.Injective (closedShapiroRestriction H A 0) := by
  apply (injective_iff_map_eq_zero (closedShapiroRestriction H A 0)).mpr
  intro x hx
  let v := (zeroIso (subgroupCoinduced H A)).hom x
  have h₁ : subgroupCoinducedValue H A 1 v.val = 0 := by
    rw [← closedShapiroRestriction_zero_val H A x, hx]
    exact congrArg Subtype.val (map_zero (zeroIso A).hom.hom)
  apply (ConcreteCategory.bijective_of_isIso (zeroIso (subgroupCoinduced H A)).hom).1
  rw [map_zero]
  apply Subtype.ext
  apply subgroupCoinduced_ext
  intro g
  have h := congrArg (subgroupCoinducedValue H A 1) (v.property g)
  change v.val.val (1 * g) = v.val.val 1 at h
  rw [one_mul] at h
  exact h.trans h₁

end ContinuousCohomology
