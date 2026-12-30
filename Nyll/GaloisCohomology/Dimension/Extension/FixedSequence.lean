/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.FixedAction
public import Nyll.GaloisCohomology.Topology.ContinuousModuleExactness

/-!
# The coefficient sequence on a quotient group

Taking fixed vectors preserves the kernel. Surjectivity on fixed vectors
then suffices for short exactness of the quotient cochain complexes.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (K : Subgroup G) [K.Normal] (S : ShortComplex (TopRep.{u} ℤ G))

/-- Apply the normal subgroup fixed-vector construction to a coefficient sequence. -/
def quotientInvariantsSequence : ShortComplex (TopRep.{u} ℤ (G ⧸ K)) :=
  ShortComplex.mk (quotientInvariantsMap K S.f) (quotientInvariantsMap K S.g) (by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom S.zero x.val))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A fixed vector in the kernel has a unique preimage and that preimage is fixed. -/
theorem quotientInvariantsSequence_exact (hf : Function.Injective S.f)
    (he : ∀ y : S.X₂, S.g y = 0 → ∃ x : S.X₁, S.f x = y) :
    ∀ y : quotientInvariants S.X₂ K, quotientInvariantsMap K S.g y = 0 →
      ∃ x : quotientInvariants S.X₁ K, quotientInvariantsMap K S.f x = y := by
  intro y hy
  obtain ⟨x, hx⟩ := he y.val (congrArg Subtype.val hy)
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  intro k
  apply hf
  change S.f.hom (S.X₁.ρ k.val x) = S.f.hom x
  rw [hom_comm_apply]
  change S.X₂.ρ k.val (S.f x) = S.f x
  rw [hx]
  exact y.property k

/-- Lifting fixed vectors gives the short exact sequence of quotient cochains. -/
theorem quotientInvariantsSequence_shortExact [LocallyCompactSpace (G ⧸ K)]
    [DiscreteTopology S.X₂] [DiscreteTopology S.X₃]
    (hf : Function.Injective S.f) (hg : Function.Surjective (quotientInvariantsMap K S.g))
    (he : ∀ y : S.X₂, S.g y = 0 → ∃ x : S.X₁, S.f x = y)
    (hA : Continuous (fun t : G × S.X₁ ↦ S.X₁.ρ t.1 t.2))
    (hB : Continuous (fun t : G × S.X₂ ↦ S.X₂.ρ t.1 t.2)) :
    ((quotientInvariantsSequence K S).map (continuousModuleComplexFunctor (G ⧸ K))).ShortExact := by
  let T := quotientInvariantsSequence K S
  have : DiscreteTopology T.X₂ := quotientInvariants_discrete S.X₂ K
  have : DiscreteTopology T.X₃ := quotientInvariants_discrete S.X₃ K
  apply continuousModuleComplex_shortExact (G ⧸ K) T
  · exact fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  · exact hg
  · exact quotientInvariantsSequence_exact K S hf he
  · exact quotientInvariants_action_continuous K hA
  · exact quotientInvariants_action_continuous K hB

end TopRep
