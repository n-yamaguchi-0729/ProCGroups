/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.InvariantCoefficientSubrepresentation
public import Nyll.GaloisCohomology.Topology.InvariantCoefficientExactness

/-!
# Factoring a discrete coefficient map through its image

Use the actual kernel and range as invariant subrepresentations.
The first short exact sequence for multiplication by p will have
these coefficients at the two ends.
-/

@[expose] public section

noncomputable section
universe u v
open CategoryTheory ContRepresentation

namespace TopRep

section

variable {R : Type v} [Ring R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : TopRep.{u} R G} (f : A ⟶ B)

omit [DiscreteTopology R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An equivariant coefficient map has an invariant kernel. -/
theorem coefficientMapKer_invariant (g : G) :
    LinearMap.ker f.hom.toContinuousLinearMap.toLinearMap ≤
      (LinearMap.ker f.hom.toContinuousLinearMap.toLinearMap).comap
        (A.ρ g).toLinearMap := by
  intro x hx
  change f x = 0 at hx
  change f (A.ρ g x) = 0
  exact (f.hom.isIntertwining g x).trans ((congrArg (B.ρ g) hx).trans (map_zero _))

/-- Kernel coefficients with their inherited topology and action. -/
abbrev coefficientKernel : TopRep.{u} R G :=
  invariantSubmoduleTopRep R G A _ (coefficientMapKer_invariant f)

/-- Image coefficients with their inherited topology and action. -/
abbrev coefficientImage : TopRep.{u} R G :=
  invariantSubmoduleTopRep R G B _ (coefficientMapRange_invariant R G A B f)

/-- The inclusion of the image into the target. -/
abbrev coefficientImageInclusion : coefficientImage f ⟶ B :=
  invariantSubmoduleInclusion R G B _ (coefficientMapRange_invariant R G A B f)

/-- The canonical surjection from a discrete module onto its image. -/
def coefficientImageProjection [DiscreteTopology A] : A ⟶ coefficientImage f := by
  let L := f.hom.toContinuousLinearMap.toLinearMap
  let m : A.ρ →ⁱL (coefficientImage f).ρ :=
    { toLinearMap := L.rangeRestrict
      cont := continuous_of_discreteTopology
      isIntertwining' := fun g ↦ by
        apply ContinuousLinearMap.ext
        intro x
        exact Subtype.ext (f.hom.isIntertwining g x) }
  exact ConcreteCategory.ofHom (C := TopRep R G) m

omit [DiscreteTopology R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A coefficient map is the composite of its projection and inclusion. -/
theorem coefficientImageProjection_comp [DiscreteTopology A] :
    coefficientImageProjection f ≫ coefficientImageInclusion f = f := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext (π₁ := A.ρ) (π₂ := B.ρ)
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- The short complex with kernel, source and image terms. -/
def coefficientImageShortComplex [DiscreteTopology A] : ShortComplex (TopRep.{u} R G) :=
  ShortComplex.mk (invariantSubmoduleInclusion R G A _ (coefficientMapKer_invariant f))
    (coefficientImageProjection f) (by
      apply TopRep.hom_ext
      apply ContIntertwiningMap.ext (π₁ := (coefficientKernel f).ρ) (π₂ := (coefficientImage f).ρ)
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext x.property)

end

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : TopRep.{u} ℤ G} (f : A ⟶ B)

/-- This short complex induces a short exact sequence on continuous cochains. -/
theorem coefficientImage_shortExact [LocallyCompactSpace G]
    [DiscreteTopology A] [DiscreteTopology B]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    ((coefficientImageShortComplex f).map (continuousModuleComplexFunctor G)).ShortExact := by
  let S := coefficientImageShortComplex f
  have : DiscreteTopology S.X₂ := inferInstanceAs (DiscreteTopology A)
  have : DiscreteTopology S.X₃ := inferInstanceAs (DiscreteTopology (coefficientImage f))
  apply continuousModuleComplex_shortExact G S
  · exact Subtype.val_injective
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  · intro y hy
    exact ⟨⟨y, congrArg Subtype.val hy⟩, rfl⟩
  · exact invariantSubmoduleTopRep_action_continuous ℤ G A _ (coefficientMapKer_invariant f) hA
  · exact hA

end TopRep
