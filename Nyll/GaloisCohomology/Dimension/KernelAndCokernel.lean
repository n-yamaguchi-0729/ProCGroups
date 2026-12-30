/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoefficientImage

/-!
# Injectivity tests on continuous cohomology

A surjection on coefficients gives an injection on cohomology in degrees
where the kernel is acyclic. For injections the relevant condition is
on the cokernel one degree lower.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A B : TopRep.{u} ℤ G} [DiscreteTopology A] [DiscreteTopology B]
  [LocallyCompactSpace G]

omit [DiscreteTopology A] [DiscreteTopology B] [LocallyCompactSpace G] in
/-- Coefficient change along a composite, evaluated at a cohomology class. -/
theorem map_coefficient_comp_apply {C : TopRep.{u} ℤ G}
    (f : A ⟶ B) (g : B ⟶ C) (i : ℕ) (x : continuousCohomology i A) :
    map (ContinuousMonoidHom.id G) (f ≫ g) i x =
      map (ContinuousMonoidHom.id G) g i (map (ContinuousMonoidHom.id G) f i x) :=
  ConcreteCategory.congr_hom (map_comp (X := A) (Y := B) (Z := C)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g i) x

omit [DiscreteTopology A] [DiscreteTopology B] in
/-- Vanishing on the first term gives injectivity on the second term. -/
theorem eq_zero_of_projection (S : ShortComplex (TopRep.{u} ℤ G))
    (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact) (i : ℕ)
    (hK : ∀ y : continuousCohomology i S.X₁, y = 0)
    (x : continuousCohomology i S.X₂)
    (hx : map (ContinuousMonoidHom.id G) S.g i x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := exists_continuousCohomology_preimage_of_map_eq_zero S hS i x hx
  rw [hK y] at hy
  exact hy.symm.trans (map_zero (map (ContinuousMonoidHom.id G) S.f i).hom)

omit [DiscreteTopology A] in
/-- Vanishing on quotient coefficients gives injectivity in the next degree. -/
theorem eq_zero_of_inclusion (f : A ⟶ B) (hf : Function.Injective f)
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (hB : Continuous (fun t : G × B ↦ B.ρ t.1 t.2)) (i : ℕ)
    (hQ : ∀ y : continuousCohomology i (coefficientRangeShortComplex ℤ G A B f).X₃, y = 0)
    (x : continuousCohomology (i + 1) A)
    (hx : map (ContinuousMonoidHom.id G) f (i + 1) x = 0) : x = 0 := by
  let S := coefficientRangeShortComplex ℤ G A B f
  have hS := coefficientRangeContinuousModule_shortExact G A B f hf hA hB
  obtain ⟨y, hy⟩ := exists_discreteCoefficientConnecting_preimage_of_map_eq_zero S hS i x hx
  exact hy.symm.trans ((congrArg (discreteCoefficientConnecting S hS i) (hQ y)).trans
    (map_zero (discreteCoefficientConnecting S hS i)))

end ContinuousCohomology
