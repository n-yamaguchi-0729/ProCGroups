/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoefficientImage
public import Nyll.GaloisCohomology.Dimension.PrimaryQuotient
public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift

/-!
# Primary vanishing and the kernel sequence

Use the long exact sequence to lift a class of order p. If the middle
cohomology group is torsion and has zero p-primary component, the same
primary vanishing follows on the right.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A B : TopRep.{u} ℤ G} (f : A ⟶ B)

/-- The short complex consisting of a coefficient morphism and its kernel. -/
def coefficientKernelSequence : ShortComplex (TopRep.{u} ℤ G) :=
  ShortComplex.mk (invariantSubmoduleInclusion ℤ G A _ (coefficientMapKer_invariant f))
    f (by
      apply ConcreteCategory.hom_ext
      intro a
      exact a.property)

/-- A surjection of discrete continuous coefficient modules and its kernel yield
a short exact sequence of continuous cochain complexes. -/
theorem coefficientKernelSequence_shortExact [LocallyCompactSpace G]
    [DiscreteTopology A] [DiscreteTopology B] (hf : Function.Surjective f)
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    ((coefficientKernelSequence f).map (continuousModuleComplexFunctor G)).ShortExact := by
  let S := coefficientKernelSequence f
  have : DiscreteTopology S.X₂ := inferInstanceAs (DiscreteTopology A)
  have : DiscreteTopology S.X₃ := inferInstanceAs (DiscreteTopology B)
  apply continuousModuleComplex_shortExact G S
  · exact Subtype.val_injective
  · exact hf
  · exact fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩
  · exact invariantSubmoduleTopRep_action_continuous ℤ G A _ (coefficientMapKer_invariant f) hA
  · exact hA

end TopRep

namespace ContinuousCohomology

open TopRep AddCommGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {p : ℕ}

/-- The outer terms of the cohomology sequence detect vanishing of the p-part
of the middle term whenever the left group is torsion. -/
theorem primaryComponent_eq_bot_of_shortExact (hp : p.Prime)
    (S : ShortComplex (TopRep.{u} ℤ G))
    (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact) (i : ℕ)
    (ht : IsAddTorsion (continuousCohomology i S.X₂))
    (h₂ : primaryComponent (continuousCohomology i S.X₂) p = ⊥)
    (h₁ : primaryComponent (continuousCohomology (i + 1) S.X₁) p = ⊥) :
    primaryComponent (continuousCohomology i S.X₃) p = ⊥ := by
  let φ := (map (ContinuousMonoidHom.id G) S.g i).hom.toLinearMap.toAddMonoidHom
  apply primaryComponent_eq_bot_of_lift hp φ ht h₂
  intro y hy
  apply exists_continuousCohomology_preimage_of_connecting_eq_zero S hS i y
  apply primaryComponent_eq_bot_iff.mp h₁
  rw [← map_nsmul, hy, map_zero]

end ContinuousCohomology
