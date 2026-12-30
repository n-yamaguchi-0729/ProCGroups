/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Multiplication
public import Nyll.GaloisCohomology.Dimension.PrimaryVanishing

/-!
# Vanishing tests on coefficients of bounded exponent

Two consecutive tests suffice to rule out primary torsion in the upper
degree, even for coefficient modules that are not torsion.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- All discrete modules annihilated by p have zero cohomology in degree i. -/
def VanishesOnExponent (p i : ℕ) : Prop :=
  ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → (∀ a : A, p • a = 0) →
    ∀ x : continuousCohomology i A, x = 0

variable {i p : ℕ} [LocallyCompactSpace G]

/-- A bound on p-dimension gives vanishing for all coefficients killed by p. -/
theorem vanishesOnExponent_of_pDimension_lt (hp : p.Prime) (hi : pDimension G p < i) :
    VanishesOnExponent G p i := by
  intro A _ hA h x
  have ht := isAddTorsion_of_primary hp.pos (primaryComponent_eq_top_of_annihilator h)
  have hb := (pDimension_le_iff G p _).mp le_rfl i hi A hA ht
  exact eq_zero_of_primary_vanishing (primaryComponent_eq_top_of_annihilator
    (nsmul_continuousCohomology_eq_zero_of_coefficients A p h i)) hb x

variable (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hA in
/-- Vanishing for coefficients killed by p gives injectivity of the projection onto pA. -/
theorem VanishesOnExponent.eq_zero_of_projection (h : VanishesOnExponent G p i)
    (x : continuousCohomology i A)
    (hx : map (ContinuousMonoidHom.id G)
      (coefficientImageProjection (p • (𝟙 A : A ⟶ A))) i x = 0) : x = 0 := by
  let f := p • (𝟙 A : A ⟶ A)
  have hK := invariantSubmoduleTopRep_action_continuous ℤ G A _ (coefficientMapKer_invariant f) hA
  exact ContinuousCohomology.eq_zero_of_projection (coefficientImageShortComplex f)
    (coefficientImage_shortExact f hA) i
    (h (coefficientKernel f) hK (nsmul_kernel_eq_zero A p)) x hx

include hA in
/-- Vanishing one degree lower gives injectivity for the inclusion of pA. -/
theorem VanishesOnExponent.eq_zero_of_inclusion (h : VanishesOnExponent G p i)
    (x : continuousCohomology (i + 1) (coefficientImage (p • (𝟙 A : A ⟶ A))))
    (hx : map (ContinuousMonoidHom.id G)
      (coefficientImageInclusion (p • (𝟙 A : A ⟶ A))) (i + 1) x = 0) : x = 0 := by
  let f := p • (𝟙 A : A ⟶ A)
  let j := coefficientImageInclusion f
  have hI := invariantSubmoduleTopRep_action_continuous ℤ G A _
    (coefficientMapRange_invariant ℤ G A A f) hA
  let hW := coefficientMapRange_invariant ℤ G _ A j
  let Q := (coefficientRangeShortComplex ℤ G _ A j).X₃
  have : DiscreteTopology Q := invariantCoefficientQuotient_discrete ℤ G A _ hW
  have hQ := invariantCoefficientQuotient_action_continuous ℤ G A _ hW hA
  exact ContinuousCohomology.eq_zero_of_inclusion j Subtype.val_injective hI hA i
    (h Q hQ (nsmul_cokernel_eq_zero A p)) x hx

include hA in
/-- Two consecutive degrees of vanishing exclude primary torsion in the upper degree. -/
theorem primaryComponent_eq_bot_of_consecutive (h : VanishesOnExponent G p i)
    (h' : VanishesOnExponent G p (i + 1)) :
    primaryComponent (continuousCohomology (i + 1) A) p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro x hx
  let f := p • (𝟙 A : A ⟶ A)
  have he := map_coefficient_comp_apply (coefficientImageProjection f)
    (coefficientImageInclusion f) (i + 1) x
  have hm := congrArg (fun t : A ⟶ A ↦ map (ContinuousMonoidHom.id G) t (i + 1) x)
    (coefficientImageProjection_comp f)
  exact h'.eq_zero_of_projection A hA x (h.eq_zero_of_inclusion A hA _
    (he.symm.trans (hm.trans ((map_nsmul_id_apply A p _ _).trans hx))))

end ContinuousCohomology
