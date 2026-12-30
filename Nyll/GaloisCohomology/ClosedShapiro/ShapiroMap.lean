/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CoinducedFunctor
public import Nyll.GaloisCohomology.Topology.ContinuousCohomologyRepresentatives

/-!
# The continuous Shapiro map

Restriction along a subgroup followed by the coefficient map of
evaluation at one is natural in the coefficient representation
(Ribes–Zalesskii, Theorem 6.10.5). Its definition is independent
of the choice of a transversal.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : TopRep.{u} ℤ H)

/-- Restriction followed by evaluation on continuous cohomology. -/
def closedShapiroRestriction (n : ℕ) :
    continuousCohomology.{0, u, u} n (subgroupCoinduced H A) →+
      continuousCohomology.{0, u, u} n A :=
  (map.{0, u, u} (subtype H) (subgroupCoinducedEval H A) n).hom.toLinearMap.toAddMonoidHom

/-- Evaluation on representatives. -/
theorem closedShapiroRestriction_π (n : ℕ) (z : cocycles.{0, u, u} (subgroupCoinduced H A) n) :
    closedShapiroRestriction H A n (π.{0, u, u} (subgroupCoinduced H A) n z) =
      π.{0, u, u} A n (cocyclesMap.{0, u, u} (subtype H) (subgroupCoinducedEval H A) n z) :=
  ConcreteCategory.congr_hom (π_map.{0, u, u} (subtype H) (subgroupCoinducedEval H A) n) z

variable {A} {B : TopRep.{u} ℤ H}

/-- Naturality of the Shapiro map in all degrees. -/
theorem closedShapiroRestriction_natural (φ : A ⟶ B) (n : ℕ)
    (x : continuousCohomology.{0, u, u} n (subgroupCoinduced H A)) :
    closedShapiroRestriction H B n
        (map.{0, u, u} (X := subgroupCoinduced H A) (ContinuousMonoidHom.id G)
           (subgroupCoinducedMap H φ) n x) =
      map.{0, u, u} (X := A) (ContinuousMonoidHom.id H) φ n (closedShapiroRestriction H A n x) := by
  have h₁ := map_comp.{0, u, u} (X := subgroupCoinduced H A)
    (ContinuousMonoidHom.id G) (subtype H)
    (subgroupCoinducedMap H φ) (subgroupCoinducedEval H B) n
  have h₂ := map_comp.{0, u, u} (X := subgroupCoinduced H A)
    (subtype H) (ContinuousMonoidHom.id H)
    (subgroupCoinducedEval H A) φ n
  have he := congrArg (fun ψ : res H.subtype (subgroupCoinduced H A) ⟶ B ↦
    map.{0, u, u} (X := subgroupCoinduced H A) (subtype H) ψ n)
    (subgroupCoinducedEval_natural H φ)
  exact ConcreteCategory.congr_hom (h₁.symm.trans (he.trans h₂)) x

end ContinuousCohomology
