/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroSurjectivity
public import Nyll.GaloisCohomology.ClosedShapiro.ShapiroInvariants
public import Nyll.GaloisCohomology.ClosedShapiro.PrimitiveExtension

/-!
# Continuous Shapiro equivalence for closed subgroups

For every closed subgroup of a profinite group, continuous cohomology
with coinduced coefficients is naturally isomorphic to the continuous
cohomology of the subgroup. This proves Ribes–Zalesskii, Theorem
6.10.5, by a cochain argument in every degree. The proof also applies
to topological coefficients without a discreteness assumption.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) (A : TopRep.{u} ℤ H)

include hH in
/-- In positive degrees a primitive downstairs lifts using the prism homotopy. -/
theorem closedShapiroRestriction_injective_succ (n : ℕ) :
    Function.Injective (closedShapiroRestriction H A (n + 1)) := by
  let : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  apply (injective_iff_map_eq_zero (closedShapiroRestriction H A (n + 1))).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := π_surjective.{0, u} (subgroupCoinduced H A) (n + 1) x
  rw [closedShapiroRestriction_π] at hx
  obtain ⟨b, hb⟩ := exists_boundary_of_π_eq_zero A n _ hx
  have he := hb.trans (cochainOfMappedCocycle (subtype H) (subgroupCoinducedEval H A)
    (n + 1) z)
  obtain ⟨v, hv⟩ := ClosedShapiro.exists_primitive H hH A n _
    (iCycles_closed (subgroupCoinduced H A) (n + 1) z) b he
  exact π_eq_zero_of_boundary (subgroupCoinduced H A) n z v hv

include hH in
/-- Injectivity of the Shapiro map in all degrees. -/
theorem closedShapiroRestriction_injective (n : ℕ) :
    Function.Injective (closedShapiroRestriction H A n) := by
  let : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  cases n with
  | zero => exact closedShapiroRestriction_injective_zero H A
  | succ n => exact closedShapiroRestriction_injective_succ H hH A n

/-- Shapiro's lemma for closed subgroups, with the actual continuous cohomology groups. -/
def closedShapiroEquiv (n : ℕ) :
    continuousCohomology.{0, u, u} n (subgroupCoinduced H A) ≃+
      continuousCohomology.{0, u, u} n A :=
  AddEquiv.ofBijective (closedShapiroRestriction H A n)
    ⟨closedShapiroRestriction_injective H hH A n, closedShapiroRestriction_surjective H hH A n⟩

/-- The equivalence is given by the canonical restriction and evaluation map. -/
theorem closedShapiroEquiv_apply (n : ℕ)
    (x : continuousCohomology.{0, u, u} n (subgroupCoinduced H A)) :
    closedShapiroEquiv H hH A n x =
      map.{0, u, u} (subtype H) (subgroupCoinducedEval H A) n x := rfl

variable {A} {B : TopRep.{u} ℤ H}

/-- The equivalence is natural in the subgroup representation. -/
theorem closedShapiroEquiv_natural (φ : A ⟶ B) (n : ℕ)
    (x : continuousCohomology.{0, u, u} n (subgroupCoinduced H A)) :
    closedShapiroEquiv H hH B n
        (map.{0, u, u} (X := subgroupCoinduced H A) (ContinuousMonoidHom.id G)
          (subgroupCoinducedMap H φ) n x) =
      map.{0, u, u} (X := A) (ContinuousMonoidHom.id H) φ n
        (closedShapiroEquiv H hH A n x) :=
  closedShapiroRestriction_natural H φ n x

end ContinuousCohomology
