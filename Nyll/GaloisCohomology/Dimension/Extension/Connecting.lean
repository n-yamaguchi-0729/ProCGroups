/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousModuleExactness

/-!
# Vanishing and lifting across a coefficient sequence

When the middle term has no cohomology in degree i+1, vanishing there for
the kernel is equivalent to surjectivity of the degree i projection.
Between consecutive vanishing degrees this is dimension shifting.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [LocallyCompactSpace G] (S : ShortComplex (TopRep.{u} ℤ G))
  (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact)

/-- The connecting map kills classes lifted from the middle term. -/
theorem discreteCoefficientConnecting_map_eq_zero (i : ℕ)
    (y : continuousCohomology i S.X₂) :
    discreteCoefficientConnecting S hS i (map (ContinuousMonoidHom.id G) S.g i y) = 0 := by
  let eB := continuousModuleHomologyIso G S.X₂ i
  let eC := continuousModuleHomologyIso G S.X₃ i
  let eA := continuousModuleHomologyIso G S.X₁ (i + 1)
  let g := HomologicalComplex.homologyMap ((continuousModuleComplexFunctor G).map S.g) i
  have he : eC.hom (g (eB.inv y)) = map (ContinuousMonoidHom.id G) S.g i y :=
    (continuousModuleHomologyIso_map_apply S.g i (eB.inv y)).trans
      (congrArg (map (ContinuousMonoidHom.id G) S.g i) (Iso.inv_hom_id_apply eB y))
  rw [← he]
  change eA.hom (hS.δ i (i + 1) rfl (eC.inv (eC.hom (g (eB.inv y))))) = 0
  have hz : hS.δ i (i + 1) rfl (g (eB.inv y)) = 0 :=
    ConcreteCategory.congr_hom (hS.comp_δ i (i + 1) rfl) (eB.inv y)
  rw [Iso.hom_inv_id_apply, hz, map_zero]

include hS

/-- Under vanishing in the middle, the obstruction to lifting is all of the
cohomology of the kernel in the next degree. -/
theorem vanishing_succ_iff_surjective (i : ℕ)
    (h : ∀ x : continuousCohomology (i + 1) S.X₂, x = 0) :
    (∀ x : continuousCohomology (i + 1) S.X₁, x = 0) ↔
      Function.Surjective (map (ContinuousMonoidHom.id G) S.g i) := by
  refine ⟨fun hz y ↦ exists_continuousCohomology_preimage_of_connecting_eq_zero
    S hS i y (hz _), ?_⟩
  intro hs x
  obtain ⟨y, rfl⟩ := exists_discreteCoefficientConnecting_preimage_of_map_eq_zero
    S hS i x (h _)
  obtain ⟨z, rfl⟩ := hs y
  exact discreteCoefficientConnecting_map_eq_zero S hS i z

/-- Shift vanishing through a short exact sequence with acyclic middle term. -/
theorem vanishing_succ_iff_of_acyclic (i : ℕ)
    (h : ∀ x : continuousCohomology i S.X₂, x = 0)
    (h' : ∀ x : continuousCohomology (i + 1) S.X₂, x = 0) :
    (∀ x : continuousCohomology (i + 1) S.X₁, x = 0) ↔
      ∀ y : continuousCohomology i S.X₃, y = 0 := by
  rw [vanishing_succ_iff_surjective S hS i h']
  constructor
  · intro hs y
    obtain ⟨x, rfl⟩ := hs y
    rw [h x, map_zero]
  · intro hz y
    exact ⟨0, (map_zero _).trans (hz y).symm⟩

end ContinuousCohomology
