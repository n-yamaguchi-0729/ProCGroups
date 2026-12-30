/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.CohomologyInflation

/-!
# Naturality of finite-quotient inflation

Equivariant coefficient maps commute with inflation both to the
ambient group and between finite quotients (Ribes–Zalesskii,
Proposition 6.5.3(a)).
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.FiniteQuotient

open ProCGroups.ContinuousMonoidHom (quotientMk)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

open CategoryTheory ContRepresentation TopRep
open ProCGroups.Categorical (quotientMapOfLECont)

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {A B : TopRep.{u} ℤ G}

/-- A commuting square of continuous coefficient morphisms induces
a commuting square of cohomology maps. -/
theorem map_comm_square {J : Type u} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (r : J →ₜ* G) {X Y : TopRep.{u} ℤ J} (s : res r.toMonoidHom A ⟶ X)
    (t : res r.toMonoidHom B ⟶ Y) (f : A ⟶ B) (g : X ⟶ Y)
    (h : (resFunctor r.toMonoidHom).map f ≫ t = s ≫ g) (n : ℕ) :
    map.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n ≫ map.{0, u, u} r t n =
      map.{0, u, u} r s n ≫ map.{0, u, u} (X := X) (ContinuousMonoidHom.id J) g n := by
  have h₁ := map_comp.{0, u, u} (X := A) (ContinuousMonoidHom.id G) r f t n
  have h₂ := map_comp.{0, u, u} (X := A) r (ContinuousMonoidHom.id J) s g n
  have he := congrArg (fun ψ : res r.toMonoidHom A ⟶ Y ↦ map.{0, u, u} (X := A) r ψ n) h
  exact h₁.symm.trans (he.trans h₂)

variable (f : A ⟶ B) (n : ℕ)

/-- The map on cohomology of a finite quotient induced by changing the coefficients. -/
def changeCoefficients (U : OpenNormalSubgroup G) : Stage A n U →+ Stage B n U :=
  (map.{0, u, u} (X := coefficient A U) (ContinuousMonoidHom.id (GroupAt U))
    (quotientInvariantsMap (U : Subgroup G) f) n).hom.toLinearMap.toAddMonoidHom

/-- Naturality of inflation to the ambient group. -/
theorem inflation_natural (U : OpenNormalSubgroup G) (x : Stage A n U) :
    inflation B n U (changeCoefficients f n U x) =
      map.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n (inflation A n U x) :=
  ConcreteCategory.congr_hom (map_comm_square (quotientMk (U : Subgroup G))
    (quotientInvariantsInclusion A (U : Subgroup G))
    (quotientInvariantsInclusion B (U : Subgroup G))
    (quotientInvariantsMap (U : Subgroup G) f) f (quotientInvariantsInclusion_natural f) n) x

/-- Naturality of every transition with respect to coefficient maps. -/
theorem transition_natural {U V : OpenNormalSubgroup G} (h : V ≤ U) (x : Stage A n U) :
    transition B n h (changeCoefficients f n U x) =
      changeCoefficients f n V (transition A n h x) :=
  ConcreteCategory.congr_hom
    (map_comm_square (quotientMapOfLECont (V : Subgroup G) (U : Subgroup G) h)
      (quotientInvariantsTransition A (M := (V : Subgroup G)) (N := (U : Subgroup G)) h)
      (quotientInvariantsTransition B (M := (V : Subgroup G)) (N := (U : Subgroup G)) h)
      (quotientInvariantsMap (U : Subgroup G) f) (quotientInvariantsMap (V : Subgroup G) f)
      (by
        apply ConcreteCategory.hom_ext
        intro a
        rfl) n) x

end ContinuousCohomology.FiniteQuotient
