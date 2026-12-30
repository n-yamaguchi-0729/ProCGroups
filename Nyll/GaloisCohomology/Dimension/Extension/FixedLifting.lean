/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.Connecting
public import Nyll.GaloisCohomology.Topology.ContinuousH0Naturality

/-!
# First cohomology and lifting invariant vectors

Naturality in degree zero turns the obstruction to an invariant lift
into the connecting class in degree one.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A B : TopRep.{u} ℤ G}

/-- Surjectivity on fixed vectors agrees with surjectivity on degree-zero cohomology. -/
theorem surjective_invariants_iff (f : A ⟶ B) :
    Function.Surjective ((invariantsFunctor ℤ G).map f) ↔
      Function.Surjective (map (ContinuousMonoidHom.id G) f 0) := by
  have h (x : continuousCohomology 0 A) :
      (zeroIso B).hom (map (ContinuousMonoidHom.id G) f 0 x) =
        (invariantsFunctor ℤ G).map f ((zeroIso A).hom x) :=
    ConcreteCategory.congr_hom (zeroIso_hom_naturality A B f) x
  have hA := ConcreteCategory.bijective_of_isIso (zeroIso A).hom
  have hB := ConcreteCategory.bijective_of_isIso (zeroIso B).hom
  constructor
  · intro hs y
    obtain ⟨z, hz⟩ := hs ((zeroIso B).hom y)
    obtain ⟨x, rfl⟩ := hA.surjective z
    exact ⟨x, hB.injective ((h x).trans hz)⟩
  · intro hs y
    obtain ⟨z, rfl⟩ := hB.surjective y
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨(zeroIso A).hom x, (h x).symm⟩

/-- Vanishing of the first cohomology of the kernel is equivalent to lifting
every fixed vector if first cohomology of the middle term vanishes. -/
theorem vanishing_one_iff_invariants_surjective [LocallyCompactSpace G]
    (S : ShortComplex (TopRep.{u} ℤ G))
    (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact)
    (h : ∀ x : continuousCohomology 1 S.X₂, x = 0) :
    (∀ x : continuousCohomology 1 S.X₁, x = 0) ↔
      Function.Surjective ((invariantsFunctor ℤ G).map S.g) :=
  (vanishing_succ_iff_surjective S hS 0 h).trans (surjective_invariants_iff S.g).symm

end ContinuousCohomology
